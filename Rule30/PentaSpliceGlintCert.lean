import Rule30.PentaSpliceGlintPatch

/-! Six possible paths coalesce at the boundary. The command
can be ordinary or altered. In both cases the motion is selected
by the raw five-cell windows, with no externally chosen branch. -/
namespace Rule30.Penta.Splice.Glint
set_option Elab.async false
set_option maxRecDepth 4096

def walker : Device := ⟨5,0xa30d4194,18⟩
def path (p c e : Bool) :=
  let first := if p then (if c then 0x3d41ff83680003d else 0x3ff1f645080003d)
    else 0x3d41ea0f7c0003d
  first ||| ((1:Nat) <<< (if e then 64 else 63))

def plan (p c e : Bool) : Plan := ⟨walker,path p c e,26⟩

theorem full (p c e : Bool) : (plan p c e).steps 65=27 := by
  cases p <;> cases c <;> cases e <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem first (p b e d c : Bool) :
    (plan p c e).check (p && c) 0 119 (Chime.start p b e d) 4=true := by
  cases p <;> cases b <;> cases e <;> cases d <;> cases c <;> decide +kernel

set_option maxHeartbeats 7000000 in
private theorem rest (p b e d c : Bool) :
    (plan p c e).check (p && c) 13 (size b d) (start p b e d c) 17=true := by
  cases p <;> cases b <;> cases e <;> cases d <;> cases c <;> decide +kernel

variable {z : Tape} {x : Row} {i t : Nat} {d : Bool}

def route (z : Tape) (i : Nat) (c : Bool) := plan (z.code i).1 c (z.code (i+1)).2

theorem pre (h : z.live x i d) (c : Bool) (l : t<13) :
    (route z i c).Correct ((z.code i).1 && c) (run x t) t := by
  have q := Plan.sound (s:=t) (t:=0) (Chime.loaded h) (first _ _ _ _ c) (by omega)
  simpa [route] using q

theorem post (h : z.live x i d) (c : Bool) (l : t<52) :
    (route z i c).Correct ((z.code i).1 && c) (run (edit x c) t) (13+t) :=
  Plan.sound (patched h c) (rest _ _ _ _ c) (by omega)

theorem block (h : z.live x i d) (l : t<65) :
    let c := (z.code i).2 || d
    (route z i c).Correct ((z.code i).1 && c) (run x t) t := by
  by_cases g : t<13
  · exact pre h _ g
  have q := post h ((z.code i).2 || d) (t:=t-13) (by omega)
  rw [original h,←run_add,show 13+(t-13)=t by omega] at q
  exact q

end Rule30.Penta.Splice.Glint
