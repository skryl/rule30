import Rule30.GridRevisitVisitQuadPulseBeatMeetEchoRun
import Rule30.GridRevisitVisitQuadPulseBeatMeetLoopInput

/-!
Literal periodic stock for the subtractor. Its 632 rays are a word of ordinary passive 12-tick fields, so inverse preparation changes no bit on this stock.
-/
namespace Rule30.Grid.Revisit.Visit
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
open Arithmetic (Unitriangular Transform)
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Quad.Pulse.Beat.Toggle.Meet.Lane.Echo

def program := route ++ Reset.route
def stock : Tape := fun i => prefixTape program empty (i%632)
def afterTest := Reset.setup stock

theorem span : Field.width program=632 := rfl

theorem copies : stock=prefixTape program stock := by
  funext i
  by_cases l : i<632
  · rw [stock,Nat.mod_eq_of_lt l]
    exact Field.early _ _ _ _ (by rwa [span])
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 632≤i)
  have h := Field.late program stock j
  rw [span] at h
  rw [h,stock,stock,show (632+j)%632=j%632 by omega]

theorem stable : Stable stock := by
  unfold Stable
  funext i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rw [copies,passiveAll]
    by_cases l : i<632
    · exact Field.early _ _ _ _ (by rwa [span])
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 632≤i)
    rw [←span,Field.late,Field.late]
    exact ih _ (by omega)

theorem fixed {s : Tape} (a : Stable s) (k : Nat) : reserve k s=s := by
  have q := Repeat.unpacked (stack k) s
  rw [stack,Field.cycle a] at q
  exact q

private theorem append (u v : List Bool) (s : Tape) :
    prefixTape (u++v) s=prefixTape u (prefixTape v s) := by
  induction u with
  | nil => rfl
  | cons b u ih => rw [List.cons_append,prefixTape,prefixTape,ih]

theorem panel : stock=delay afterTest := by
  rw [afterTest,delay,Reset.setup,fixed stable,fixed (prepend _ stable),←append]
  exact copies

theorem period (i : Nat) : stock (i+632)=stock i := by
  rw [stock,stock,show (i+632)%632=i%632 by omega]

end Quad.Pulse.Beat.Toggle.Meet.Lane.Echo

end Rule30.Grid.Revisit.Visit
