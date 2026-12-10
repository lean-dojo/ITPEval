module

import Lake.Build.InitFacets
import all Lake.Build.Module
import all Lake.CLI.Main
import Lake.DSL

open Lake

namespace LakeFleet

/-- Run one native Lake action with one fetch redirected. Recursive requests made through
Lake's normal index keep their usual keys, result types and memoized jobs. -/
private def withFetch (key : BuildKey) [FamilyOut BuildData key α]
    (replacement : FetchM (Job α)) (action : FetchM β) : FetchM β := .mk fun index =>
  action.run fun info =>
    if h : info.key = key then
      cast (by rw [h]; simp) (replacement.run index)
    else index info

/-- Only the direct import table and elaboration trace are consumed on this path.
The stock presetup remains responsible for IR generation, editor setup and exports. -/
private def batchImports (mod : Module) : FetchM (Job ModuleImportInfo) := do
  -- Fetching the canonical job also registers every originally required IR action.
  -- Lake's build monitor waits for these jobs and propagates their failures.
  let full ← mod.importInfo.fetch
  let header ← (← mod.header.fetch).await
  unless header.isModule && mod.plugins.isEmpty && mod.dynlibs.isEmpty &&
      mod.leanArgs.isEmpty && mod.weakLeanArgs.isEmpty && !mod.shouldPrecompile && !mod.shouldPrecompileImports do return full
  unless (← (← mod.precompileImports.fetch).await).isEmpty do return full
  let mut seen : Lean.NameSet := {}
  let mut result : Job ModuleImportInfo := .pure (ModuleImportInfo.nil mod.name)
  for imp in header.imports do
    let deps ← findModules imp.module
    if deps.size > 1 then return full
    let some dep := deps[0]? | continue
    if seen.contains imp.module || imp.module == mod.name then return full
    seen := seen.insert imp.module
    if imp.isMeta || imp.importAll || !dep.postponeCompile then
      result := result.zipWith (sync := true) (·.addImport false imp ·) (← dep.fetchExportInfo)
    else
      let exports ← dep.exportInfo.fetch
      let artifacts ← dep.elabArts.fetch
      let view := exports.zipWith (sync := true) (fun info (arts : ModuleOutputArtifacts) =>
        let paths := #[arts.olean.path] ++ (arts.oleanServer?.map (·.path)).toArray
        (info, Lean.ImportArtifacts.ofArrays #[paths])) artifacts
      result := result.zipWith (sync := true) (fun prior (info, paths) =>
        -- Retaining the server part lets Lake promote a direct entry encountered
        -- again under a transitive meta/all import before the compiler is invoked.
        {prior with directArts := prior.directArts.insert imp.module paths,
                    trace := prior.trace.mix info.transTrace |>.mix info.artsTrace.withoutInputs}) view
  return result

private def batchElab (mod : Module) : FetchM (Job ModuleOutputArtifacts) := do
  if !mod.postponeCompile then return ← mod.recBuildElabArts
  let presetup := withFetch mod.importInfo.key (batchImports mod) (Module.recFetchPreSetup mod)
  withFetch mod.presetup.key presetup mod.recBuildElabArts

/-- Stock Lake awaits these prerequisites inside callbacks because elaboration normally
finishes after them. Once elaboration can finish earlier, express the waits as job
edges so even a one-lane build leaves the task manager free to run their producers. -/
private def fullIR (mod : Module) : FetchM (Job ModuleOutputArtifacts) := do
  let elaborated ← mod.elabArts.fetch
  let setup ← mod.presetup.fetch
  let ready := elaborated.zipWith (sync := true) (fun arts _ => arts) setup
  withFetch mod.elabArts.key (pure ready) mod.recBuildIRArts

private def fullExports (mod : Module) : FetchM (Job ModuleExportInfo) := do
  let elaborated ← mod.elabArts.fetch
  let imports ← mod.importInfo.fetch
  let ready := elaborated.zipWith (sync := true) (fun arts _ => arts) imports
  withFetch mod.elabArts.key (pure ready) mod.computeExportInfo

/-- A project or dependency may replace any built-in facet. Lake stores the actual
closures in a persistent map. An identity mismatch conservatively keeps its scheduler. -/
private unsafe def usesBuiltinFacetsImpl (ws : Workspace) : BaseIO Bool := do
  for name in [Module.elabArtsFacet, Module.presetupFacet, Module.importInfoFacet,
      Module.exportInfoFacet, Module.metaExportInfoFacet, Module.irArtsFacet] do
    let some cfg := ws.facetConfigs.get? name | return false
    let some builtin := initFacetConfigs.get? name | return false
    unless ptrEq cfg builtin do return false
  return true

@[implemented_by usesBuiltinFacetsImpl]
private def usesBuiltinFacets (_ws : Workspace) : BaseIO Bool := pure false

/-- The stable Lake build entry point with a workspace-local elaboration facet. -/
private def build : CliM PUnit := do
  processOptions lakeOption
  let opts ← getThe LakeOptions
  let config ← mkLoadConfig opts
  let ws ← loadWorkspace config
  let ws := if ← usesBuiltinFacets ws then
    ws.addModuleFacetConfig (name := Module.elabArtsFacet) (mkFacetJobConfig batchElab)
      |>.addModuleFacetConfig (name := Module.irArtsFacet) (mkFacetJobConfig fullIR)
      |>.addModuleFacetConfig (name := Module.exportInfoFacet) (mkFacetJobConfig fullExports (buildable := false))
  else ws
  let specs ← parseTargetSpecs ws (← takeArgs)
  if specs.isEmpty && !opts.allowEmpty then
    logWarning "no targets specified and no default targets configured"
    if opts.failLv ≤ .warning then exit 1
  for spec in specs do
    unless spec.buildable do throw <| .invalidBuildTarget spec.info.key.toSimpleString
  let outputsPackage? ← match opts.outputsFile?, opts.package? with
    | some _, some pkg => some <$> parsePackageSpec ws pkg
    | some _, none => pure (some ws.root)
    | none, some _ => error "`--package` requires `-o`"
    | none, none => pure none
  ws.runBuild (buildSpecs specs) (mkBuildConfig opts (out := .stdout) (showSuccess := true) outputsPackage?)

end LakeFleet

public def main (args : List String) : IO UInt32 := do
  let some dir ← IO.getEnv "LEV_FLEET_SESSION" | throw <| IO.userError "missing Lakefleet session"
  let dir := System.FilePath.mk dir
  let run : CliM PUnit := do
    modifyThe LakeOptions fun opts => { opts with
      lakeInstall? := opts.lakeInstall?.orElse fun _ => opts.leanInstall?.map LakeInstall.ofLean
      leanInstall? := opts.leanInstall?.map fun inst =>
      {inst with lean := dir / "lean", leanir := dir / "leanir"} }
    processLeadingOptions lakeOption
    if ← getWantsHelp then IO.println (help "build") else LakeFleet.build
  run.run args
