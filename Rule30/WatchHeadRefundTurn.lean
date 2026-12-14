import Rule30.WatchHeadRefund

/-!
On a refund the slots released are exactly 1 through d−1. Slot d
and the arbitrary higher payload survive. On the small charge no
slot is released. The whole turn always consumes one 46-tick block.
-/
namespace Rule30.HeadRefund
open HeadSlots (State plus minus free)

variable {n : Nat} {s : State}

theorem Valid.release (h : Valid n s) (p : 0<s.gap) (i : Nat) :
    (turn s).slots.testBit i=
      (if 0<i ∧ i<s.gap then false else s.slots.testBit i) := by
  obtain ⟨m,a⟩ := h.state.factor
  have b := h.state.rank.2
  have q : 1<2^s.gap := Nat.pow_le_pow_right (by decide : 0<2) p
  have e : s.slots=2^s.gap*(2*m+1)+(2^s.gap-1) := by omega
  rw [turn,if_neg (by omega)]
  change (s.phase+1).testBit i=_
  rw [a,Nat.testBit_two_pow_mul_add _ q,e,
    Nat.testBit_two_pow_mul_add _ (by omega),Nat.testBit_two_pow_sub_one,
    show (1:Nat).testBit i=decide (0=i) by exact Nat.testBit_two_pow (n:=0)]
  by_cases g : i<s.gap
  · by_cases z : i=0
    · simp [z,g]
    simp [g,z,Nat.ne_of_gt (show 0<i by omega),show 0<i by omega,show ¬0=i by omega]
  simp [g]

theorem Valid.calculate (h : Valid n s) (p : 0<s.gap) :
    (turn s).gap=0 ∧
    wallet (turn s).slots+(if s.gap=1 then 0 else fee s.gap)=wallet s.slots := by
  have f := h.state.rank.2
  rw [turn,if_neg (by omega)]
  refine ⟨rfl,?_⟩
  by_cases g : s.gap=1
  · rw [if_pos g]
    rw [g] at f
    change wallet (s.phase+1)+0=wallet s.slots
    rw [show s.phase+1=s.slots by omega,Nat.add_zero]
  obtain ⟨m,b⟩ := h.state.factor
  have c := scale (show 2≤s.gap by omega)
  rw [c,Nat.mul_assoc] at b
  rw [c] at f
  rw [if_neg g]
  change (s.phase+1+1)/4+fee s.gap=(s.slots+1)/4
  omega

theorem Valid.finish (h : Valid n s) (p : 0<s.gap) :
    Valid n (turn s) ∧ (turn s).gap=0 ∧
    (if s.gap=1 then u n (turn s)=u n s ∧ v n (turn s)=v n s+1
     else u n (turn s)=v n s ∧ v n (turn s)=v n s) := by
  obtain ⟨a,b⟩ := h.calculate p
  have z := h.funds
  have e := h.state.rank.2
  have even : s.phase%2=0 := by
    obtain ⟨m,g⟩ := h.state.factor
    rw [g,show 2^s.gap=2*2^(s.gap-1) by
      rw [Nat.mul_comm,←Nat.pow_succ,show (s.gap-1).succ=s.gap by omega],Nat.mul_assoc]
    omega
  refine ⟨⟨h.even,?_,?_⟩,a,?_⟩
  · rw [turn,if_neg (by omega)]
    apply ready h.even (m:=s.phase/2)
    change s.phase+1+1=2*(s.phase/2+1)
    omega
  · rw [a,show fee 0=0 by decide]
    split at b <;> omega
  unfold v u
  rw [a,show fee 0=0 by decide]
  split
  next l =>
    rw [if_pos l] at b
    rw [l,show fee 1=1 by decide] at z ⊢
    omega
  next l =>
    rw [if_neg l] at b
    omega

theorem Valid.advance (h : Valid n s) : Valid n (turn s) := by
  by_cases e : s.gap=0
  · exact (h.issue e).1
  exact (h.finish (by omega)).1

theorem Valid.clock (h : Valid n s) : (turn s).phase=s.phase+1 := by
  rw [turn]
  split
  next e => rw [h.state.clock,State.blocks,e]
  simp [State.phase]

theorem Valid.two (h : Valid n s) (e : s.gap=0) :
    turn (turn s)=⟨s.slots+2,0⟩ := by
  have g := (h.issue e).2.2.1
  have z := h.state.limit
  have a : (turn s).gap≠0 := by omega
  rw [turn,if_neg a,h.clock,show s.phase=s.slots by simp [State.phase,e]]

end Rule30.HeadRefund
