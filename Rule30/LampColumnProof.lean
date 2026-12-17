import Rule30.LampColumnSieve
import Rule30.LampColumnStartup

/-!
One stationary trace recognizes precisely the spatial literal on the
remote gate encoding. There is no lower bound on the candidate date
and no need to supply the polarity, pass number or location of the wave.
-/
namespace Rule30.Quick.LampColumn

open LampRelay (input initial launch choice memory station view literal)
open Seven.Jump (positive saved)

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 11000

def position (p q : Bool) : Int := 1+↑(station q)-↑(station p)

variable (n : Nat) (g : Fin 16) (a b : Bool) (u : Nat)

theorem positionTest (q : Bool) (t : Nat) :
    report (run (view q (initial n g a b u)) (launch n+t)) ↔
      reads (position (choice g a b) q) (run (row (memory n g a b u)) t) := by
  unfold report reads
  apply forall_congr'
  intro i
  apply forall_congr'
  intro l
  rw [←run_add,←run_add,←LampRelay.shift,←LampRelay.active n g a b u (t+i),view,view,
    Nat.add_assoc,position,show ↑(station q)+(1:Int)=
      ↑(station (choice g a b))+(1+↑(station q)-↑(station (choice g a b))) by omega]

theorem mounted (q : Bool) (t : Nat) :
    report (run (view q (initial n g a b u)) (launch n+t)) ↔
      q=choice g a b ∧ literal.fires (run (row (memory n g a b u)) t) := by
  rw [positionTest]
  have h := LampRelay.ready n g a b u
  cases e : choice g a b <;> cases q
  · exact (exactRead h t).trans (and_iff_right rfl).symm
  · exact iff_of_false (east h t) (fun k => Bool.noConfusion k.1)
  · exact iff_of_false (west h t) (fun k => Bool.noConfusion k.1)
  exact (exactRead h t).trans (and_iff_right rfl).symm

theorem allRows (t : Nat) :
    report (run (input n g a b u) t) ↔ literal.fires (run (input n g a b u) t) := by
  rw [LampRelay.low,input]
  by_cases lt : t<launch n
  · exact iff_of_false (startup n g a b u (positive g) t lt)
      (by rintro ⟨_,i,e,_⟩;omega)
  let d := t-launch n
  have e : t=launch n+d := by unfold d;omega
  rw [e,mounted,LampRelay.agrees,LampRelay.timed (LampRelay.ready n g a b u)]
  simp only [Nat.add_left_cancel_iff]

variable (w : List Bool)

/-- The time argument here denotes the first sample of the trace. -/
theorem exact (t : Nat) :
    let z := (LampRelay.code n g).row (a::b::w)
    report (run z t) ↔ literal.fires (run z t) := by
  dsimp only
  rw [LampRelay.encoded]
  exact allRows n g a b (saved w) t

end Rule30.Quick.LampColumn
