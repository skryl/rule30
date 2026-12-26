import Rule30.SuccinctTernaryMeterFeedback
import Rule30.SuccinctTernaryMeterState

/-!
A finite sequence of zero-conditioned operations consumes the count
of an arbitrary arithmetic prefix on one launch. The inverse scan
of the continuation depends on the chosen prefix length. This does
not provide a compact or self-extending instruction supply.
-/
namespace Rule30.Succinct.Ternary
open RingScan
open ForwardLoom.Bobbin.Relay
open Rail.Profile.TwentyThree.ArrayBit.Parallel
open Field Field.Pair Field.Pair.Prime
open Rail.Profile.Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open SelectMap
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000

namespace Meter.Feedback
open Weight (State)
open Ripple (history)

def series : List Bool → Tape → Tape
  | [],s => s
  | b::v,s => send b (series v s)

def result : List Bool → Nat → Fin 5 → Nat × Fin 5
  | [],i,a => (i,a)
  | b::v,i,_ => result v (next i b) (Ternary.state (marker i b))

theorem many {x s : Tape} {n i : Nat} {a : Fin 5}
    (v : List Bool) (l : 2≤n) (h : State x n i a) (d : drop x n=series v s) :
    State (steps x (145000*v.length)) (n+205176*v.length) (result v i a).1 (result v i a).2 ∧
    drop (steps x (145000*v.length)) (n+205176*v.length)=s := by
  induction v generalizing x n i a with
  | nil => exact ⟨h,d⟩
  | cons b v ih =>
    rw [series] at d
    obtain ⟨u,z⟩ := branch b l h d
    have r := ih (by omega) u z
    rw [←steps_add,show 145000+145000*v.length=145000*(b::v).length by
      rw [List.length_cons,Nat.mul_succ,Nat.add_comm],
      show n+205176+205176*v.length=n+205176*(b::v).length by rw [List.length_cons,Nat.mul_succ];omega] at r
    exact r

def prepare (s : Stream) (j : Nat) (y : Tape) :=
  Rec.concat Finger.header 36 (tape (blocks s j) (reserve 1 (reserve (cost j) y)))

theorem handoff (s : Stream) (j : Nat) (y : Tape) :
    let x := prepare s j y
    State (steps x (12+12*cost j)) (36+195134*j) (hits s j) (Ternary.state (incoming s j)) ∧
      drop (steps x (12+12*cost j)) (36+195134*j)=y := by
  have e : Future (prepare s j y) 36 (history.reverse++pattern 2) := by
    apply Race.Guard.agree (by decide) (Finger.start [])
    intro i l
    rw [prepare,Finger.prepare,Rec.concat,Rec.concat,if_pos l,if_pos l]
  obtain ⟨h,m⟩ := Live.split e
  have t : Rail.Profile.trace (steps (prepare s j y) 12) 36 12=history := h
  have d : drop (steps (prepare s j y) 12) 36=tape (blocks s j) (reserve (cost j) y) := by
    rw [Repeat.before,t,prepare,Rec.tail]
    have r := Weight.waiting (blocks s j) (reserve 1 (reserve (cost j) y)) 1
    rw [reserve,Repeat.packed] at r
    exact r
  have z : State (steps (prepare s j y) 12) 36 0 2 := ⟨rfl,⟨m⟩⟩
  dsimp only
  rw [steps_add]
  exact Weight.move (arrival s j) (by decide) z d (Nat.zero_add _)

end Meter.Feedback
end Rule30.Succinct.Ternary
