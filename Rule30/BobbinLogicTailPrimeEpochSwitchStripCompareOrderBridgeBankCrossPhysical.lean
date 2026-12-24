import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankCrossDecode

/-! Two independent literal bits, or one bit and a comparison,
realize the same physical interface. Either form works across
arbitrarily large distances chosen before selecting either operand. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Cross

def literal (d i j : Nat) (w : Nat → Bool) (b r : Bool) := deepRow d j (set w i b) r

def counts (a c d i j : Nat) (w : Nat → Bool) (b r : Bool) :=
  if r then compare a c d j (set w i b) else compare c a d j (set w i b)

theorem pins (d i j : Nat) (w : Nat → Bool) :
    family (literal d i j w) (Deep.path Deep.origin d).time i j w :=
  fun b r => recovered d j (set w i b) r

theorem supplied (a c : Nat) (l : a<c) (d i j : Nat) (w : Nat → Bool) :
    family (counts a c d i j w) (route (clockPort a c) d).time i j w := by
  intro b r
  cases r with
  | true =>
    have h := compared a c d j (set w i b)
    rw [decide_eq_true (by omega)] at h
    rw [counts,if_pos rfl]
    exact h
  | false =>
    have h := compared c a d j (set w i b)
    rw [decide_eq_false (by omega),show clockPort c a=clockPort a c from samePort c a] at h
    rw [counts,if_neg (by decide)]
    exact h

theorem far (n : Nat) : ∃i j : Nat,n<i ∧ compatible i j ∧ n<delay i j := by
  have h (u : Nat) : u≤tap u := by
    induction u with
    | zero => exact Nat.zero_le _
    | succ u ih => exact Nat.le_trans (Nat.succ_le_succ ih) (taller defect (Nat.lt_succ_self _))
  let i := n+1
  let j := tap i+2*n+4
  let k := tap j+2*n+4
  have a := h i
  have b := h j
  have c := h k
  have e : tap i+2*n+4≤tap j := b
  have f : tap j+2*n+4≤tap k := c
  have l : n<i := Nat.lt_succ_self _
  have p : i<j := by unfold j;omega
  have q : j<k := by unfold k;omega
  by_cases u : tap i%2=tap j%2
  · exact ⟨i,j,l,⟨p,u⟩,by unfold delay;omega⟩
  by_cases v : tap i%2=tap k%2
  · exact ⟨i,k,l,⟨Nat.lt_trans p q,v⟩,by unfold delay;omega⟩
  exact ⟨j,k,Nat.lt_trans l p,⟨q,by omega⟩,by unfold delay;omega⟩

theorem arbitrary (n : Nat) :
    ∃i j : Nat,n<i ∧ compatible i j ∧ n<delay i j ∧
    ∀d : Nat,∀w : Nat → Bool,∀k : Nat,
      all (literal d i j w) (Deep.path Deep.origin d).time i j w k ∧
      ∀a c : Nat,a<c → all (counts a c d i j w) (route (clockPort a c) d).time i j w k := by
  obtain ⟨i,j,l,g,b⟩ := far n
  exact ⟨i,j,l,g,b,fun d w k => ⟨common (pins d i j w) g k,
    fun a c z => common (supplied a c z d i j w) g k⟩⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Cross
