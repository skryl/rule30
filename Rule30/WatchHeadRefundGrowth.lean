import Rule30.WatchHeadRefundLocal

/-!
The block clock is fixed. Every positive address is allocated,
released and allocated again arbitrarily late. Large fees recur
after the balances themselves have exceeded an arbitrary threshold.
-/
namespace Rule30.HeadRefund
open HeadSlots (State free low minus)

variable {x : Row} {r n i : Nat} {s : State}

theorem Valid.odd (h : Valid n s) (g : s.phase%2=1) :
    s.gap=0 ∧ s.slots=s.phase := by
  have d := h.state.rank.2
  by_cases e : s.gap=0
  · rw [e,Nat.pow_zero] at d
    exact ⟨e,by omega⟩
  obtain ⟨m,k⟩ := h.state.factor
  have q : 2^s.gap=2*2^(s.gap-1) := by
    rw [Nat.mul_comm,←Nat.pow_succ,show (s.gap-1).succ=s.gap by omega]
  rw [q,Nat.mul_assoc] at k
  omega

theorem Machine.recurs (h : Machine x r n s) (p : 0<i) (k : Nat) :
    ∃ t q,k<t ∧ q.gap=0 ∧ free q.slots=i ∧ k<u n q ∧ k<v n q ∧
      Machine (run x (46*t)) (r+46*t) n q := by
  let m := 2*(k+minus (n/2))+s.phase+2
  let b := 2^i*(2*m+1)
  have top : 2*m+1≤b := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  have even : b%2=0 := by
    unfold b
    rw [show 2^i=2*2^(i-1) by
      rw [Nat.mul_comm,←Nat.pow_succ,show (i-1).succ=i by omega],Nat.mul_assoc]
    omega
  let t := b-s.phase-1
  have g := h.forever t
  obtain ⟨f,c⟩ := h.valid.each t
  have eq : (visit s t).phase+1=b := by unfold t m at *;omega
  obtain ⟨d,a⟩ := f.odd (by omega)
  have l : free (visit s t).slots=i := by rw [free,a,eq];exact HeadSlots.least _ _
  have w : k<u n (visit s t) := by
    rw [u,wallet,a,eq]
    unfold m at top
    omega
  have m0 := f.gap.1
  rw [d,show fee 0=0 by decide] at m0
  exact ⟨_,_,by unfold t;unfold m at top;omega,d,l,w,by omega,g⟩

theorem Machine.churn (h : Machine x r n s) (p : 0<i) (k : Nat) :
    ∃ t q,k<t ∧ Machine (run x (46*t)) (r+46*t) n q ∧ q.gap=0 ∧
      q.slots.testBit i=true ∧ (turn (turn q)).slots.testBit i=false ∧
      free (HeadRefund.again q i).slots=i ∧
      (turn (HeadRefund.again q i)).slots.testBit i=true := by
  obtain ⟨t,q,g,e,a,_,_,b⟩ := h.recurs (i:=i+1) (by omega) k
  have l : i<free q.slots := by omega
  have f := b.again e p l
  have w := b.reuse e p l
  exact ⟨t,q,g,b,e,(HeadSlots.first _).2 _ l,w.2.2.2.1,f.2.1,f.2.2.2⟩

theorem Machine.large (h : Machine x r n s) (k : Nat) :
    ∃ t q,k<t ∧ Machine (run x (46*t)) (r+46*t) n q ∧ q.gap=0 ∧ k<v n q ∧
      u n q+k<u n (turn q) ∧ v n (turn q)=v n q ∧
      u n (turn (turn q))=u n q ∧ v n (turn (turn q))=v n q := by
  obtain ⟨t,q,g,e,a,_,v0,b⟩ := h.recurs (i:=k+2) (by omega) k
  obtain ⟨f,_,d,w,l⟩ := b.valid.issue e
  have z := (f.finish (by omega)).2.2
  rw [if_neg (by omega)] at z
  have r0 := b.valid.gap.1
  rw [e,show fee 0=0 by decide] at r0
  have cost : k<fee (free q.slots) := by
    rw [a,fee,if_neg (by omega),Nat.add_sub_cancel]
    exact Nat.lt_two_pow_self
  exact ⟨_,_,g,b,e,v0,by omega,l,by omega,by omega⟩

end Rule30.HeadRefund
