import Rule30.DoubleRelayFreshPairRead

/-!
Every desired sequence of two-bit test values can be imposed
without changing the input or commands. These edits are external
causal tests. The unedited trace remains the ordinary source run.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.PairEdit
open Serial (writeTime seenTime)
set_option Elab.async false

def prior (s : Supply) (z : Bits) (w : Schedule) : Nat → Bits
  | 0 => z
  | k+1 => Admission.next (w k s.later.length)

def choose (s : Supply) (z : Bits) (w : Schedule) (k : Nat) : Tests
  | 0 => combine (prior s z w k) (w k 0)
  | p+1 => combine (w k p) (w k (p+1))

theorem cancel (x y : Bits) : combine x (combine x y)=y := by simp [combine]

variable (s : Supply) (z : Bits) (w : Schedule)

theorem imposed (k p : Nat) (l : p≤s.later.length) :
    pair s z (choose s z w) k p=w k p := by
  induction k generalizing p with
  | zero =>
    induction p with
    | zero =>
      rw [(young _ _ _ _).1,choose,prior,state,cancel]
    | succ p ih =>
      rw [(crossing _ _ _ _ _ (by omega)).1,choose,ih (by omega),cancel]
  | succ k ih =>
    induction p with
    | zero =>
      have a : state s z (choose s z w) (k+1)=prior s z w (k+1) := by
        rw [(controls _ _ _ k).2.2.2.2,out,ih _ (by omega),prior]
      rw [(young _ _ _ _).1,choose,a,cancel]
    | succ p hp =>
      rw [(crossing _ _ _ _ _ (by omega)).1,choose,hp (by omega),cancel]

theorem assignments (k p : Nat) (l : p≤s.later.length) :
    view s z (choose s z w) (held s k p)=w k p := by
  rw [heldAt _ _ _ _ _ l,imposed _ _ _ _ _ l]

theorem readings (k j : Nat) (l : j<s.later.length) :
    let v := view s z (choose s z w)
    let c := cross s k j
    v (c 0)=w k j ∧ ((v (c 0)).1 ^^ (v (c 1)).1)=bit (old s k) j ∧
      v (c 2)=w k j ∧ v (held s k (j+1))=w k (j+1) := by
  obtain ⟨_,a,_,b,_,g⟩ := crossing s z (choose s z w) k j l
  rw [imposed _ _ _ _ _ (by omega)] at a b
  exact ⟨a,g,b,assignments _ _ _ _ _ (by omega)⟩

theorem selected (k : Nat) :
    let x := view s z (choose s z w)
    ((x (reuse s k 0)).1,(x (reuse s k 1)).1)=w k s.later.length := by
  obtain ⟨a,b,_⟩ := controls s z (choose s z w) k
  dsimp only
  rw [a,b,out,imposed _ _ _ _ _ (by omega)];rfl

theorem report (t : Nat) :
    signal.fires (trace s z (choose s z w) t) ↔
      ∃ k i,i<6 ∧ t=seenTime (marker s k i) ∧ w k s.later.length=target i := by
  rw [detect]
  have h (k : Nat) : out s z (choose s z w) k=w k s.later.length :=
    imposed _ _ _ _ _ (by omega)
  simp only [h]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.PairEdit
