import Rule30.CouplerStripeQuartetSync
import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankSource

/-! The four-command instruction stream remembers the incoming
pulse, even on different runs. Seven consecutive instruction words
recover the current pulse. No shorter tail period is possible when
the half-period is a power of two. -/
namespace Rule30.WriteChain.Quartet
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
open Strip.Head.Train.Compare.Order.Bridge.Bank (samePair)

theorem recover {x y : Row} {s t : Nat} {k : Int}
    (e : ∀j,j<7 → word x k (s+j)=word y k (t+j)) : ray x s k=ray y t k := by
  have g : samePair x y s t (k+6) 7 := by
    intro u l
    rw [show k+6+1=k+7 by omega]
    exact Prod.mk.inj (e u l)
  exact g.recover (by decide) k (by omega) (by omega)

variable {x : Row} {s t P : Nat} {k : Int}

theorem Source.later (h : Source x s k P) (l : s≤t) : Source x t k P :=
  ⟨fun i u => h.zero _ (by omega),fun i u => h.flips _ (by omega),h.stays l⟩

theorem Source.period (h : Source x s k P) (z : P%6=2 ∨ P%6=4)
    (a : s+8*(2*P+20)≤t) : word x k (t+2*P)=word x k t := by
  have e (u : Nat) : ray x (s+u) k=ray x (s+2*P+u) k := by
    rw [show s+2*P+u=s+u+P+P by omega,h.flips _ (by omega),h.flips _ (by omega),
      Bool.not_not]
  have d (i : Nat) (b : i≤9) := h.sync (h.later (t:=s+2*P) (by omega)) z e i b
    (t-s) (by omega)
  have v := d 6 (by decide)
  have w := d 7 (by decide)
  rw [show s+2*P+(t-s)=t+2*P by omega,show s+(t-s)=t by omega] at v w
  exact Prod.ext v.symm w.symm

theorem Source.alternate (h : Source x s k P) (a : s≤t) (n : Nat) :
    ray x (t+P*(2*n+1)) k=(!ray x t k) := by
  induction n with
  | zero => simpa using h.flips t a
  | succ n ih =>
    rw [show 2*(n+1)+1=2*n+1+1+1 by omega,Nat.mul_succ,Nat.mul_succ,
      ←Nat.add_assoc,←Nat.add_assoc,h.flips _ (by omega),h.flips _ (by omega),
      Bool.not_not,ih]

theorem multiple (n d : Nat) (e : ¬ 2^(n+1) ∣ d) :
    ∃j m,d*j=2^n*(2*m+1) := by
  induction n generalizing d with
  | zero => exact ⟨1,d/2,by simp only [Nat.pow_zero,Nat.mul_one,Nat.one_mul];omega⟩
  | succ n ih =>
    by_cases a : 2 ∣ d
    · obtain ⟨b,rfl⟩ := a
      have w : ¬2^(n+1) ∣ b := by
        intro u
        apply e
        rw [Nat.pow_succ,Nat.mul_comm]
        exact Nat.mul_dvd_mul_left _ u
      obtain ⟨j,m,g⟩ := ih b w
      exact ⟨j,m,by rw [Nat.mul_assoc,g,Nat.pow_succ,←Nat.mul_assoc,Nat.mul_comm 2]⟩
    exact ⟨2^(n+1),d/2,by rw [Nat.mul_comm,show 2*(d/2)+1=d by omega]⟩

end Rule30.WriteChain.Quartet
