import Rule30.OneClock

/-! Independent replay from raw row pairs, outside the proof.
A dot is allowed only where the device ignores both payloads. -/
open Rule30 Rule30.One

def target : Plan.Target where
  prog := ⟨2,by decide,fun i => if i.val=0 then [true] else []⟩
  mark := ⟨1,by decide⟩
  width := 2
  expands := by decide
  fits := by
    intro i
    change (if i.val=0 then [true] else []).length≤2
    split <;> decide

def decode (s : String) : IO Line := do
  match s.trim.toList with
  | f::n::rest =>
    unless (f::n::rest).all (fun c => c=='0' || c=='1') do
      throw (IO.userError "invalid cell")
    return ⟨f=='1',n=='1',rest.map (·=='1')⟩
  | _ => throw (IO.userError "missing header")

def nameOfMode : Mode target → String
  | .read .. => "read"
  | .grow .. => "grow"
  | .wait .. => "wait"
  | .hit => "hit"
  | .dead => "dead"

def main : IO Unit := do
  let h ← IO.getStdin
  let mut d := One.initial target
  repeat
    let s ← h.getLine
    if s.isEmpty then break
    if s.trim=="." then
      if d.clock.val=0 || nameOfMode d.state.mode=="grow" then
        throw (IO.userError "missing active row")
      d := feed target d ⟨false,false,[]⟩ ⟨false,false,[]⟩
    else
      let x ← decode s
      let y ← decode (←h.getLine)
      d := feed target d x y
      IO.println s!"{nameOfMode d.state.mode} {d.state.count}"
