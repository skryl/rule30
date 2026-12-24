import Rule30.CouplerStripeQuartetCarryCheck0
import Rule30.CouplerStripeQuartetCarryCheck1
import Rule30.CouplerStripeQuartetCarryCheck2
import Rule30.CouplerStripeQuartetCarryCheck3

/-! The raw target agreement flag must switch. The bound uses
only the two incoming bits being complements. -/
namespace Rule30.WriteChain.Quartet
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

theorem bounded (s : State) (a b q : Bool) : Descent depth s a b q := by
  cases a <;> cases b
  · exact check0 s.1 s.2 q
  · exact check2 s.1 s.2 q
  · exact check1 s.1 s.2 q
  exact check3 s.1 s.2 q

structure Playing (f : Nat → State) (a b : Nat → Bool) : Prop where
  next : ∀i,∃q,f (i+1)=nextPair (f i) q
  left : ∀i,a (i+1)=emit (f i).1 (a i)
  right : ∀i,b (i+1)=emit (f i).2 (b i)

variable {f : Nat → State} {a b : Nat → Bool}

theorem Playing.limit (h : Playing f a b) (v : Bool) (t n : Nat)
    (same : ∀i,i≤n → (a (t+i) ^^ b (t+i))=v) :
    n≤measure depth (f t) (a t) (b t) := by
  induction n generalizing t with
  | zero => omega
  | succ n ih =>
    obtain ⟨q,e⟩ := h.next t
    have g := (bounded (f t) (a t) (b t) q).2
    rw [←e,←h.left t,←h.right t] at g
    have d := g ((same 0 (by omega)).trans (same 1 (by omega)).symm)
    have u := ih (t+1) (fun i l => by
      rw [show t+1+i=t+(i+1) by omega]
      exact same (i+1) (by omega))
    omega

theorem Playing.switch (h : Playing f a b) (v : Bool) :
    ∃i,i≤(if v then 13 else 9) ∧ (a i ^^ b i)≠v := by
  apply Classical.byContradiction
  intro bad
  have e := h.limit v 0 (if v then 13 else 9) (fun i l => by
    rw [Nat.zero_add]
    exact Classical.byContradiction fun g => bad ⟨i,l,g⟩)
  have u := (bounded (f 0) (a 0) (b 0) true).1
  have g : (a 0 ^^ b 0)=v :=
    Classical.byContradiction fun m => bad ⟨0,Nat.zero_le _,m⟩
  cases x : a 0 <;> cases y : b 0 <;> cases v <;> simp [x,y] at g u e <;> omega

end Rule30.WriteChain.Quartet
