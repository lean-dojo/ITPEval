module

import Lake.DSL
import all Lake.CLI.Main

open Lake

/-- Run the project's own Lake CLI with remote launchers for the two module
compiler actions. The sysroot, compiler hash and artifact paths stay the same. -/
public def main (args : List String) : IO UInt32 := do
  let some dir ← IO.getEnv "LEV_FLEET_SESSION"
    | throw <| IO.userError "missing Lakefleet session"
  let dir := System.FilePath.mk dir
  let build : CliM PUnit := do
    modifyThe LakeOptions fun opts => { opts with
      lakeInstall? := opts.lakeInstall?.orElse fun _ => opts.leanInstall?.map LakeInstall.ofLean
      leanInstall? := opts.leanInstall?.map fun inst =>
        { inst with lean := dir / "lean", leanir := dir / "leanir" } }
    Lake.lake
  build.run ("build" :: args)
