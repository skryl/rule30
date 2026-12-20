import Rule30.BobbinLogicTailResonance

/-! A common delay lower bound, with no assumptions about the input
word or what the surrounding clock is doing. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Resonance
open Action (rep below)
set_option Elab.async false
set_option maxHeartbeats 500000

theorem invisible (w xs : Tape) (k : Nat) (h : xs.length ≤ 3*k/2) :
    Action.act (rep w (5^k)) xs=xs := by
  induction k using Nat.strongRecOn generalizing w xs with
  | ind k ih =>
    by_cases small : xs.length ≤ k
    · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le small
      rw [Nat.pow_add,rep.mul]
      exact (Scale.copies ⟨Action.order w xs _ rfl,rfl⟩ _).1
    have g : 2 ≤ k := by omega
    obtain ⟨m,e⟩ : ∃m,k=m+2 := ⟨k-2,by omega⟩
    subst k
    cases xs with | nil => simp at small | cons p xs =>
      cases xs with | nil => simp at small | cons q xs =>
        cases xs with | nil => simp at small | cons r xs =>
          simp only [List.length_cons] at h
          let u := below (rep w 25) [p,q,r]
          have a : Action.act (rep w 25) [p,q,r]=[p,q,r] ∧
              below (rep w 25) [p,q,r]=u := ⟨firstThree w p q r,rfl⟩
          have b := Scale.copies a (5^m)
          have c : 5^(m+2)=25*5^m := by rw [Nat.add_comm,Nat.pow_add]
          rw [c,rep.mul]
          change Action.act _ ([p,q,r]++xs)=_
          rw [Action.extend,b.1,b.2,ih m (by omega) u xs (by omega)]
          rfl

theorem multiples (w xs : Tape) (k n : Nat) (h : xs.length ≤ 3*k/2) :
    Action.act (rep w (5^k*n)) xs=xs := by
  rw [rep.mul]
  exact (Scale.copies ⟨invisible w xs k h,rfl⟩ n).1

theorem congruent (w xs : Tape) (k a b : Nat) (h : xs.length ≤ 3*k/2)
    (e : a%5^k=b%5^k) :
    Action.act (rep w a) xs=Action.act (rep w b) xs := by
  have r (n : Nat) : Action.act (rep w n) xs=Action.act (rep w (n%5^k)) xs := by
    have u : n=5^k*(n/5^k)+n%5^k := by rw [Nat.add_comm,Nat.mod_add_div]
    conv => lhs;rw [u]
    rw [rep.add,Action.append,multiples w xs k _ h]
  rw [r a,r b,e]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Resonance
