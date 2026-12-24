import Architect

/-! Export both native formats in one environment, including inferred dependencies.
Run from the Lake package with the implementation entry point as argument. -/

open Lean Architect

def main (args : List String) : IO Unit := do
  let entry :: filterArgs := args | throw (IO.userError "expected module name")
  let root := entry.toName
  let prefixes := filterArgs.map (·.toName)
  let base : System.FilePath := ".lake/build/blueprint"
  runEnvOfImports #[root] {} do
    let mut modules := #[]
    let mut graph := #[]
    for mod in (← getEnv).header.moduleNames do
      unless root.getRoot.isPrefixOf mod do continue
      unless prefixes.isEmpty || prefixes.any (fun p => p.isPrefixOf mod) do continue
      let contents ← getBlueprintContents mod
      if contents.isEmpty then continue
      modules := modules.push mod
      for content in contents do
        let .node node := content | continue
        let (s, p) ← node.toNode.inferUses
        unless s.leanOk && p.leanOk && node.hasLean && !node.notReady do
          throwError "unfinished blueprint node: {node.name}"
        graph := graph.push (Json.mkObj [
          ("node", node.toJson), ("statementUses", toJson s.uses),
          ("proofUses", toJson p.uses)])
      outputJsonResults base mod (← moduleToJson mod)
      discard <| outputLatexResults base mod (← moduleToLatexOutput mod)
    outputLibraryJson base root modules
    outputLibraryLatex base root modules
    IO.FS.writeFile (base / (entry ++ ".graph.json")) (Json.arr graph).pretty
