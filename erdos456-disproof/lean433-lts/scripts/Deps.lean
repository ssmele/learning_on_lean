import Erdos456Work.Check
open Lean Meta

partial def depClosure (env : Environment) (root : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack := #[root]
  while h : stack.size > 0 do
    let n := stack.back
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    if let some ci := env.find? n then
      for c in ci.type.getUsedConstants do stack := stack.push c
      if let some v := ci.value? (allowOpaque := true) then
        for c in v.getUsedConstants do stack := stack.push c
      match ci with
      | .inductInfo i => for c in i.ctors do stack := stack.push c
      | .ctorInfo i => stack := stack.push i.induct
      | _ => pure ()
  return seen

run_meta do
  let env ← getEnv
  let s := depClosure env `erdos_456_parts_i_disproved
  let mut out : Array String := #[]
  for n in s.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[idx.toNat]!
    let ms := m.toString
    unless ms.startsWith "LeanLab" || ms.startsWith "Erdos456Work" do continue
    let mut r ← findDeclarationRanges? n
    let mut k := n
    while r.isNone && !k.isAnonymous do
      k := k.getPrefix
      r ← findDeclarationRanges? k
    match r with
    | some rr => out := out.push s!"{ms}\t{n}\t{rr.range.pos.line}\t{rr.range.endPos.line}"
    | none => out := out.push s!"{ms}\t{n}\t0\t0"
  IO.FS.writeFile "deps.tsv" (String.intercalate "\n" out.toList)
  logInfo m!"{s.size} constants total, {out.size} in LeanLab/Erdos456Work"
