import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankTrioCube

/-! A complementary value of the middle register can be followed
from any prior settled write into a later change of the target.
The comparison uses two stretches of one orbit. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Trio
open Carrier (Agree ray)

variable {x : Row} {s i j k p v u d : Nat} {q r sign : Bool}

def opposed (x : Row) (s j d : Nat) :=
  ∀t : Nat,s≤t → Agree (↑j-1) (ray x (t+d)) (ray x t) ∧
    bit x j (t+d)=(!bit x j t)

theorem complementary (a : Window x s i j k p) (h : d=p+p ∨ d=p+p+cycle p) :
    opposed x s j d := by
  intro t l
  have g := a.mid t l
  rcases h with h|h
  · subst d; exact ⟨g.lower,g.flip⟩
  have z := a.second
  have f := (a.high (t+(p+p)) (by omega)).lower
  rw [h,←Nat.add_assoc]
  exact ⟨fun y b => (f _ (by omega)).trans (g.lower _ b),(f _ (by omega)).trans g.flip⟩

theorem matchOld (a : Window x s i j k p) (l : s≤u) :
    ∃d : Nat,(d=p+p ∨ d=p+p+cycle p) ∧ bit x k (u+d)=bit x k u := by
  by_cases h : bit x k (u+(p+p))=bit x k u
  · exact ⟨p+p,Or.inl rfl,h⟩
  refine ⟨p+p+cycle p,Or.inr rfl,?_⟩
  rw [←Nat.add_assoc,highFlip a (by omega)]
  exact (show ∀a b : Bool,a≠b → (!a)=b by decide) _ _ h

theorem reaches (a : Window x s i j k p) (l : s≤v) (h : Block x v i j k p q r sign)
    (n : Nat) (b : Bool) :
    ∃m d : Nat,
      let t := v+p*m
      n≤m ∧ m<n+8 ∧ (d=p+p ∨ d=p+p+cycle p) ∧ opposed x s j d ∧
      bit x i t=q ∧ bit x i (t+d)=q ∧
      bit x j t=r ∧ bit x j (t+d)=(!r) ∧
      bit x k t=b ∧ bit x k (t+d)=b ∧
      pulse x k t≠pulse x k (t+d) ∧ bit x k (t+1)≠bit x k (t+d+1) := by
  obtain ⟨m,g,w,f,y,c⟩ := h.all n q r b
  let t := v+p*m
  have large : s≤t := by unfold t;omega
  obtain ⟨d,z,e⟩ := matchOld a large
  have o := complementary a z
  have low : bit x i (t+d)=q := ((o t large).1 _ (by have b := a.first;omega)).trans f
  have mid : bit x j (t+d)=(!r) := (o t large).2.trans (congrArg Bool.not y)
  have high := e.trans c
  have last : output x i j k q r sign (t+d) := by
    rcases z with z|z
    · rw [z,show t+(p+p)=v+p*(m+2) by unfold t;rw [Nat.mul_add,Nat.mul_two];omega]
      exact h.write _
    rw [z,show t+(p+p+cycle p)=v+p*(m+6) by unfold t cycle;rw [Nat.mul_add];omega]
    exact h.write _
  have first : output x i j k q r sign t := h.write m
  have iq : bit x i t=q := f
  have ir : bit x j t=r := y
  have ic : bit x k t=b := c
  have l1 : pulse x k t=test q r sign (bit x i t) (bit x j t) := first.2.1
  have l2 : pulse x k (t+d)=test q r sign (bit x i (t+d)) (bit x j (t+d)) := last.2.1
  have diff : test q r sign q r≠test q r sign q (!r) :=
    (show ∀q r b : Bool,test q r b q r≠test q r b q (!r) by decide) _ _ _
  refine ⟨m,d,g,w,z,o,iq,low,ir,mid,ic,high,?_,?_⟩
  · change pulse x k t≠pulse x k (t+d)
    rw [l1,l2,iq,ir,low,mid]
    exact diff
  change bit x k (t+1)≠bit x k (t+d+1)
  rw [first.2.2,last.2.2,ic,high,iq,low,ir,mid]
  exact fun g => diff (Bool.xor_right_inj.mp g)

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Trio
