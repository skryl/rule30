import Rule30.PentaSplicePatch

namespace Rule30.Penta.Splice
open Rule30.Two.Feedback Rule30.Two.Feedback.Control
open Rule30.Two.Feedback.Five (Held packet)
open Packet Stride Plan.Packed Routing Routing.Op
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y : Row} {b c d e p : Bool}

theorem packetAt (u v : Program) (d : Bool) :
    Has (walk (seed (u++v) d) u.length) 0 8 (packet (state (stateAt u d))) := by
  have h := (chain (u:=u) (v:=v) (setup (u++v) d)).data
  intro i l
  rw [h i l,walk,walk,same (n:=u.length) (by simp) (by omega)]

theorem trace (u v : Program) (d : Bool) :
    run (seed (u++v) d) (65*u.length) (7-27*↑u.length)=stateAt u d :=
  ((packetAt u v d) 7 (by decide)).symm.trans (by cases stateAt u d <;> rfl)

theorem receive (u v : Program) (p b d : Bool) :
    let x := seed (u++(p,b)::v) d
    run x (65*u.length) (-1-27*↑u.length)=b ∧
    run x (65*u.length+13) (-4-27*↑u.length)=(b || stateAt u d) ∧
    run x (65*u.length+13) (-17-27*↑u.length)=p ∧
    run x (65*u.length+65) (-20-27*↑u.length)=op p b (stateAt u d) := by
  let w := u++(p,b)::v
  have h := chain (u:=u) (v:=(p,b)::v) (setup w d)
  rw [load] at h
  obtain ⟨c,e,a,_⟩ := causal h

  rw [position] at c e a
  have l : u.length+1≤w.length := by simp [w]
  dsimp only
  refine ⟨?_,?_,?_,?_⟩ <;> rw [same l (by omega)]
  · exact (pins h).1
  · exact c
  · exact e
  · exact a


end Rule30.Penta.Splice
