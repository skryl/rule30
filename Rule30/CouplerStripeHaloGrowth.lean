import Rule30.CouplerStripeHaloFrame

/-! At each fixed depth only finitely many ticks can have an entirely
alternating west up to that depth below the right light front. -/
namespace Rule30.WriteChain.Halo
open Strip
open Rule30.Coupler
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Center.Reverse (word short)
open Coupler.Stripe (ray)

def Short (x : Row) (k t : Nat) : Prop :=
  ∀i : Int, i≤↑t-↑k → run x t i=stripe i

def sample (x : Row) (r k t : Nat) := word (ray x t) (-(↑k)) (k+r+2)

variable {x : Row} {r k s t : Nat}

theorem Start.record (h : Start x r) (u : Short x k s) (v : Short x k t)
    (g : sample x r k s=sample x r k t) : s=t := by
  have localEq (i : Int) (a : -↑k≤i) (b : i≤↑r+1) : ray x s i=ray x t i := by
    have p := congrArg (fun z => z.testBit (i+↑k).toNat) g
    dsimp only [sample] at p
    rw [Center.word_bit _ _ (by omega),Center.word_bit _ _ (by omega),
        show -(↑k:Int)+↑(i+↑k).toNat=i by omega] at p
    exact p
  have phase (i : Int) : stripe (i+↑s)=stripe (i+↑t) := by
    have b := localEq (↑r+1) (by omega) (by omega)
    rw [h.1.shifted _ _ (by omega),h.1.shifted _ _ (by omega)] at b
    rw [Bool.eq_iff_iff] at b ⊢
    simp only [stripe,decide_eq_true_eq] at b ⊢
    omega
  apply h.apart
  funext i
  by_cases a : i< -↑k
  · rw [Stripe.ray,Stripe.ray,Stripe.offset,Stripe.offset,u _ (by omega),
      v _ (by omega),phase]
  by_cases b : i≤↑r+1
  · exact localEq i (by omega) b
  rw [h.1.shifted _ _ (by omega),h.1.shifted _ _ (by omega),phase]

theorem Start.deep (h : Start x r) (k : Nat) : ∃m,∀t≥m,¬Short x k t := by
  have p (n : Nat) : ∃m,∀t≥m,Short x k t → n≤sample x r k t := by
    induction n with
    | zero => exact ⟨0,fun _ _ _ => Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨m,g⟩ := ih
      by_cases a : ∃s,Short x k s ∧ sample x r k s=n
      · obtain ⟨s,l,e⟩ := a
        refine ⟨s+m+1,fun t f b => ?_⟩
        have q := g t (by omega) b
        have z : sample x r k t≠n := by
          intro c
          have d := h.record b l (c.trans e.symm)
          omega
        omega
      refine ⟨m,fun t f b => ?_⟩
      have q := g t f b
      have z : sample x r k t≠n := fun e => a ⟨t,b,e⟩
      omega
  obtain ⟨m,g⟩ := p (2^(k+r+2))
  exact ⟨m,fun t f b => Nat.not_lt_of_ge (g t f b) (short ..)⟩

end Rule30.WriteChain.Halo
