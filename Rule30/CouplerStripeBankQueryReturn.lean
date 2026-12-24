import Rule30.CouplerStripeBankQueryPort

/-! Every full turn restores all lower taps. Even turns read the stored answer, odd turns its complement. The eastern marker is also available after the second full turn. -/
namespace Rule30.WriteChain.Bank.Query
open Carrier (ray Agree)
open Strip.Head.Train.Compare.Order.Bridge.Bank
open Strip.Head.Train.Compare.Order.Bridge.Bank.Relay (record)
set_option Elab.async false
set_option maxRecDepth 4200
set_option maxHeartbeats 1000000

variable {x y : Row} {n t : Nat} {w : Nat → Bool} {a h b q : Bool}

theorem lap (z : installed y t n w q) (k : Nat) :
    installed y (t+span n*k) n w (q ^^ decide (k%2=1)) := by
  induction k with
  | zero => simpa using z
  | succ k ih =>
    let s := t+span n*k
    have g := Degree.renewed ih (span n)
    have r : installed y (s+span n) n w (ray y (s+span n) (tap n)) := by
      apply Relay.equivalent g
      intro i l
      have u := gap l
      exact ((unchanged ih 0) (tap i) (by omega)).trans (lower ih i l)
    have f : ray y (s+span n) (tap n)=(!(q ^^ decide (k%2=1))) := by
      have e := flips ih 0
      simpa only [Strip.Head.Train.Compare.Order.Bridge.Bank.get,Nat.zero_add,Nat.add_zero,
        ih.2.1,s] using e
    have e : decide ((k+1)%2=1)=(!decide (k%2=1)) := by
      by_cases d : k%2=1
      · rw [decide_eq_false (by omega),decide_eq_true d];rfl
      rw [decide_eq_true (by omega),decide_eq_false d];rfl
    rw [f] at r
    rw [Nat.mul_succ,←Nat.add_assoc,e,show ∀v u : Bool,(v ^^ !u)=(!(v ^^ u)) by decide]
    exact r

theorem expose (c : At x t n w a h b) (k : Nat) (l : 0<k) :
    (∀i,i<n → ray x (t+span n*k) (tap i)=w i) ∧
    ray x (t+span n*k) (tap n)=(value t n w a h b ^^ decide (k%2=1)) := by
  obtain ⟨y,z⟩ := Shield.possible t n w (value t n w a h b)
  have m : span n≤span n*k := Nat.le_mul_of_pos_right (span n) l
  have p := minSpan n
  have g := lap z k
  constructor
  · intro i d
    have r := gap d
    have e := (bind c z).west.after (span n*k)
    rw [←Carrier.add,←Carrier.add] at e
    exact (e _ (by omega)).trans (lower g i d)
  rw [Carrier.add,track (bind c z) (by omega),←Carrier.add,g.2.1]

theorem install (c : At x t n w a h b) (k : Nat) (l : 3≤k) :
    installed x (t+span n*k) n w (value t n w a h b ^^ decide (k%2=1)) := by
  obtain ⟨y,z⟩ := Shield.possible t n w (value t n w a h b)
  have m : span n*3≤span n*k := Nat.mul_le_mul_left _ l
  have p := minSpan n
  have g := lap z k
  refine ⟨?_,(expose c k (by omega)).2,?_⟩
  · intro i d
    exact (steady c z (by omega : span n<span n*k) i (by omega)).trans (g.1 i d)
  rw [Carrier.add]
  apply light (bind c z) _ (complement z) (by omega)
  rw [Nat.add_comm (span n)]
  exact complement z 1

theorem even (c : At x t n w a h b) (k : Nat) :
    installed x (t+span n*(4+2*k)) n w (value t n w a h b) := by
  have v := install c (4+2*k) (by omega)
  rw [decide_eq_false (by omega : ¬(4+2*k)%2=1),Bool.xor_false] at v
  exact v

end Rule30.WriteChain.Bank.Query
