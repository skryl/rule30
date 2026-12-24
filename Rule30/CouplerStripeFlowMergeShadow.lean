import Rule30.CouplerStripeFlowMergeScene

/-! The bit just west of a pulse is fixed by the first undisturbed
bit two sites east. Compare pulses one tick apart. Their first two
rays cross exactly the same stripe, so this eastern bit must be
constant from some date on. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Flow.Merge
open Switch.Register (right Shared)
open Coupler.Stripe (Alt Gate)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {x y z w : Row} {a b : Int} {t u v g : Nat}

theorem Pulse.left (p : Pulse x y a t) :
    Rule30.run y t (a-1)=(!Rule30.run x (t+1) (a+2)) := by
  have d := p.low (t+1+1) (by omega)
  rw [Rule30.run,Rule30.step,Rule30.localRule,Int.add_sub_cancel,
    p.low _ (Nat.le_refl _),show a+1+1=a+2 by omega,p.kept _ (a+2) (by omega)] at d
  have e : Rule30.run y (t+1) a=(!Rule30.run y t (a-1)) := by
    rw [Rule30.run,Rule30.step,Rule30.localRule,p.high]
    simp
  rw [e] at d
  exact (show ∀m n : Bool,((!m) ^^ (false || n))=false → m=(!n) by decide) _ _ d

theorem Scene.parallel (s : Scene x z a b t g) (p : Pulse x y a u) (q : Pulse x w a v)
    (l : t≤u) (m : t≤v) (n : Nat) (e : n≤g) :
    Rule30.run y (u+n) (a+↑n-1)=Rule30.run w (v+n) (a+↑n-1) ∧
    Rule30.run y (u+n) (a+↑n)=Rule30.run w (v+n) (a+↑n) := by
  have h := s.width
  induction n with
  | zero =>
    rw [Nat.add_zero,Nat.add_zero,Int.natCast_zero,Int.add_zero,p.high,q.high,
      p.left,q.left,s.strip _ (by omega) _ (by have := s.apart;omega),
      s.strip _ (by omega) _ (by have := s.apart;omega)]
    exact ⟨rfl,rfl⟩
  | succ n ih =>
    obtain ⟨d,f⟩ := ih (by omega)
    have c (i : Int) (r : a+↑n<i) (k : i≤b+1) :
        Rule30.run y (u+n) i=Rule30.run w (v+n) i := by
      rw [p.kept _ _ (by omega),q.kept _ _ (by omega),
        s.strip _ (by omega) _ k,s.strip _ (by omega) _ k]
    rw [←Nat.add_assoc,←Nat.add_assoc,show a+↑(n+1:Nat)=a+↑n+1 by omega,
      Int.add_sub_cancel,Rule30.run,Rule30.run]
    constructor
    · rw [Rule30.step,Rule30.step,d,f,c _ (by omega) (by omega)]
    rw [Rule30.step,Rule30.step,Int.add_sub_cancel,f,c _ (by omega) (by omega),
      c _ (by omega) (by omega)]

theorem Scene.agree (s : Scene x z a b t g) (l : t≤u) (m : t≤v) :
    Rule30.run x (u+g+1) (b+2)=Rule30.run x (v+g+1) (b+2) := by
  obtain ⟨y,p,p'⟩ := s.pulses u l
  obtain ⟨w,q,q'⟩ := s.pulses v m
  have e := (s.parallel p q l m g (Nat.le_refl _)).1
  rw [←s.width,p'.left,q'.left] at e
  exact (show ∀r d : Bool,(!r)=(!d) → r=d by decide) _ _ e

end Rule30.WriteChain.Select.Bank.Vote.Flow.Merge
