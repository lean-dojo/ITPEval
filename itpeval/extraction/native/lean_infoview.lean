import Lean

open Lean Elab

/-! Record goal changes at source tactics and individual rewrites in a checked module. -/

deriving instance ToJson for String.Pos.Raw

private def writeChange (out : IO.FS.Handle) (ctx : ContextInfo) (t : TacticInfo) : IO Unit := do
  let some pos := t.stx.getPos? true | return
  let some stop := t.stx.getTailPos? true | return
  if pos >= stop then return
  let before := (← ({ ctx with mctx := t.mctxBefore } : ContextInfo).ppGoals t.goalsBefore).pretty.trimAscii.toString
  let after := (← ({ ctx with mctx := t.mctxAfter } : ContextInfo).ppGoals t.goalsAfter).pretty.trimAscii.toString
  if before != after then
    out.putStrLn (Json.mkObj [("pos", toJson pos), ("endPos", toJson stop),
                              ("stateBefore", toJson before), ("stateAfter", toJson after)]).compress

private partial def writeStates (out : IO.FS.Handle) (tree : InfoTree)
    (context : Option ContextInfo := none) (inSequence := false) : IO Unit := do
  match tree with
  | .context child t => writeStates out t (child.mergeIntoOuter? context) inSequence
  | .hole _ => pure ()
  | .node info children =>
    if let .ofTacticInfo t := info then
      if inSequence then
        if let some ctx := context then writeChange out ctx t
      let seq := t.stx.getKind
      let nested := seq == ``Parser.Tactic.tacticSeq1Indented || seq == ``Parser.Tactic.tacticSeqBracketed ||
        seq == ``Parser.Tactic.rewriteSeq
      for child in children do writeStates out child context nested
    else
      for child in children do writeStates out child context false

private def projectOptions : List String → Options → IO Options
  | [], opts => pure opts
  | key :: value :: rest, opts => do
    let name := key.toName
    let opts ← match (← getOptionDecls).find? name with
      | some decl => Language.Lean.setOption opts decl name value
      | none => pure (opts.set name value)  -- An import can register the option.
    projectOptions rest opts
  | _, _ => throw (IO.userError "expected option name/value pairs")

private def checkErrors (messages : MessageLog) : IO Unit := do
  if messages.hasErrors then
    for message in messages.toList do
      if message.severity == .error then IO.eprintln (← message.toString)
    throw (IO.userError "Lean reported errors while collecting proof states")

unsafe def main (args : List String) : IO Unit := do
  let file :: dest :: settings := args | throw (IO.userError "expected a source and an output file")
  enableInitializersExecution
  let opts ← projectOptions settings {}
  let input := Parser.mkInputContext (← IO.FS.readFile file) file
  let (header, parserState, messages) ← Parser.parseHeader input
  let name ← moduleNameOfFileName file (some ".")
  let (env, messages) ← processHeader header opts messages input (mainModule := name)
  checkErrors messages
  let cmd := Command.mkState env messages (← Language.Lean.reparseOptions opts)
  let state ← IO.processCommands input parserState {cmd with infoState.enabled := true}
  checkErrors state.commandState.messages
  let out ← IO.FS.Handle.mk dest .write
  for tree in state.commandState.infoState.trees do writeStates out tree
