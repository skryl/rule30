import Rule30.HiddenTileTwigCancel

/-! On the finite board the final turn obeys the same binary
recurrence. The alarm is equivalent to its actual occupancy. -/
namespace Rule30.HiddenTile.Twig
open Willow (Slot older newer)

variable {N k m : Nat} {i : Slot}

theorem state.add (f : Feed) (i : Slot) (n a b : Nat) :
    state f n i (a+b)=state f (n+a) (state f n i a) b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [←Nat.add_assoc,state,state,ih,Nat.add_assoc]

theorem state.next (r : Rules) (k : Nat) (i : Slot) :
    older (state (compile r) 0 i (k+2))=
      r (k+1) (older (state (compile r) 0 i (k+1))) (older (state (compile r) 0 i k)) := by
  simp only [state,Nat.zero_add,compile,step,Willow.pair.left,Willow.pair.right]

theorem valueAt (h : k≤N) (f : Feed) (i : Slot) :
    value (board f N i older) N k=older (state f 0 i k) := (uniform h f i).2.2.2.1

theorem uniformFeedback (r : Rules) (h : k+2≤N) (i : Slot) :
    let x := board (compile r) N i older
    Raw (launch x N (k+2)) (r (k+1) (value x N (k+1)) (value x N k)) := by
  dsimp only
  rw [valueAt (by omega),valueAt (by omega),←state.next r k i]
  exact uniform h _ _

theorem finalFeedback (r : Rules) (k : Nat) (i : Slot) :
    let x := board (compile r) (k+2) i older
    let a := value x (k+2) k
    let b := value x (k+2) (k+1)
    let c := r (k+1) b a
    Raw (launch x (k+2) (k+2)) c ∧ Recorded (run x) (k+2) c := by
  dsimp only
  refine ⟨uniformFeedback _ (Nat.le_refl _) _,?_⟩
  rw [valueAt (by omega),valueAt (by omega),←state.next r k i]
  exact measured ..

theorem difference (i : Slot) (k m : Nat) (a : older (state rhythm 0 i k)=true) :
    (older (state rhythm 0 i (k+1+m)) ^^ older (modified rhythm i k m))=decide (m%3≠1) := by
  have e : state rhythm 0 i k=Willow.pair true (newer (state rhythm 0 i k)) := by
    rw [←a,pair.restore]
  have w : state rhythm 0 i (k+1)=rotate (Willow.pair true (newer (state rhythm 0 i k))) :=
    congrArg rotate e
  rw [state.add,Nat.zero_add,w]
  exact response _ _ _

theorem sampled (h : k≤N) (f : Feed) (i : Slot) :
    Cedar.occupied (launch (board f N i older) N k) ↔ older (state f 0 i k)=true :=
  (uniform h _ _).2.2.2.2

end Rule30.HiddenTile.Twig
