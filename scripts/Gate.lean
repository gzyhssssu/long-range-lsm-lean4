import Lean
/-!
Gate check, run outside the agents' sandbox:

  lake env lean --run Gate.lean <Module> <theorem>=<spec> ...

Imports `<Module>` programmatically, so no syntax or command defined by the checked code can change how this
file is parsed. For each pair it prints one JSON line: the theorem exists, is a theorem, its type is exactly the
constant `<spec>` (a locked `Prop`), and the axioms it depends on.
-/
open Lean

def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def checkPair (env : Environment) (thm spec : Name) : IO Json := do
  let base := [("theorem", toJson thm.toString), ("spec", toJson spec.toString)]
  let fail (why : String) : Json := Json.mkObj (base ++ [("ok", toJson false), ("reason", toJson why)])
  match env.find? spec with
  | none => return fail "spec constant not found"
  | some _ =>
  match env.find? thm with
  | none => return fail "theorem not found"
  | some (.thmInfo info) =>
    if info.type != Expr.const spec [] then
      return fail s!"type is not exactly {spec}"
    let ctx : Core.Context := { fileName := "<gate>", fileMap := default }
    let (axArr, _) ← (collectAxioms thm : CoreM (Array Name)).toIO ctx { env := env }
    let axs : List Name := axArr.toList
    let bad : List Name := axs.filter (fun a => !allowed.contains a)
    let axJson := toJson (axs.map Name.toString)
    if bad.isEmpty then
      return Json.mkObj (base ++ [("ok", toJson true), ("axioms", axJson)])
    else
      return Json.mkObj (base ++ [("ok", toJson false), ("axioms", axJson),
        ("reason", toJson s!"disallowed axioms: {bad}")])
  | some _ => return fail "constant exists but is not a theorem"

def main (args : List String) : IO UInt32 := do
  match args with
  | [] => IO.eprintln "usage: Gate.lean <Module> thm=spec ..."; return 2
  | m :: pairs =>
    initSearchPath (← findSysroot)
    let env ← importModules #[{ module := m.toName }] {} (trustLevel := 0)
    if pairs.isEmpty then IO.eprintln "No theorem/spec pairs supplied"; return 2
    let mut passed := true
    for p in pairs do
      let result ← match p.splitOn "=" with
        | [t, s] => checkPair env t.toName s.toName
        | _ => pure (Json.mkObj [("ok", toJson false), ("reason", toJson s!"bad pair {p}")])
      IO.println result.compress
      unless (result.getObjValAs? Bool "ok").toOption == some true do
        passed := false
    return if passed then 0 else 1
