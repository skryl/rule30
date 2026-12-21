import Rule30.GridRevisitMajorityTrailRotorScript

/-!
An infinite period-500 supply is identical on every branch. Any finite prefix runs first. Thereafter the generated comparison either pays one pulse per contact forever or pays none.
-/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field
open Twin.Stage Field.Pair.BoundaryPulse
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
set_option Elab.async false

namespace Trail
variable {x y s : Tape} {n i j k : Nat} {a b c : Carry} {u v w : Trace}

open Field.Pair.Prime
open Field.Pair.Trio (Panel)
variable {r : Word} {z : Bool}


namespace Rotor
variable {p : Field.Pair.Bits} {q : Triple}
set_option maxHeartbeats 40000000
set_option maxRecDepth 14000

open Ripple (history)
open Field.Pair.Trio

def stock (i : Nat) := tape (feedback false) empty (i%500)

theorem period (i : Nat) : stock (i+500)=stock i := by
  simp [stock]

theorem expose : stock=tape (feedback false) stock := by
  funext i
  by_cases h : i<500
  · rw [stock,Nat.mod_eq_of_lt h]
    exact Field.Pair.Prime.early _ _ _ _ (by rw [feedback_width];exact h)
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 500≤i)
  have e := congrFun (Field.Pair.Prime.tail (feedback false) stock) r
  rw [drop,feedback_width] at e
  rw [e,Nat.add_comm,period]

theorem unscan (w : List Tile) (s : Tape) :
    Repeat.unscan history (tape w s)=tape w (Repeat.unscan history s) := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [tape,tape,Field.Pair.Prime.passive,ih]

theorem stable : Stable stock := by
  unfold Stable
  funext i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rw [expose,unscan]
    by_cases h : i<500
    · exact Field.Pair.Prime.early _ _ _ _ (by rw [feedback_width];exact h)
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 500≤i)
    have g (s : Tape) := congrFun (Field.Pair.Prime.tail (feedback false) s) r
    simp only [drop,feedback_width] at g
    rw [g,g]
    exact ih r (by omega)

theorem supply (w : List Tile) : Stable (tape w stock) := by
  unfold Stable
  rw [unscan,show Repeat.unscan history stock=stock from stable]

theorem paid (s : Tape) (h : Stable s) (k : Nat) : reserve k s=s := by
  have a := Repeat.unpacked (stack k) s
  rw [show fillTrace (stack k) s=s from cycle h k] at a
  exact a

theorem build_eq (v : List Command) : build v stock=tape (layout v) stock := by
  induction v with
  | nil => rfl
  | cons c v t =>
    rw [build,Command.assemble,t,paid _ (supply _) _,layout,tape_append]

theorem endless (hn : 2≤n) (h : Present x n i q) (d : drop x n=stock) (k : Nat) :
    let y:=steps x (336*k)
    let m:=n+500*k
    Present y m (i+k*(guard q).toNat) (stateAfter q (holds k)) ∧
      guard (stateAfter q (holds k))=guard q ∧ drop y m=stock := by
  have a : build (holds k) stock=stock ∧ chargeOf (holds k)=28*k ∧
      span (layout (holds k))=500*k := by
    induction k with
    | zero => exact ⟨rfl,rfl,rfl⟩
    | succ k t =>
      rw [holds,build,t.1,Command.assemble,paid _ stable,Command.code,
        chargeOf,t.2.1,Command.debit,layout,Command.code,span_append,feedback_width,t.2.2]
      exact ⟨expose.symm,by omega,by omega⟩
  have e := execute hn h (d.trans a.1.symm)
  dsimp only at e ⊢
  rw [a.2.1,a.2.2,←Nat.mul_assoc,(amplified _ _).1] at e
  exact ⟨e.1,(amplified _ _).2,e.2⟩

end Rotor
end Trail

end Rule30.Grid.Revisit.Majority
