import Rule30.CouplerStripeSelectBankLatchCycle
import Rule30.CouplerStripeSelectBankLatchUpdate

/-! The register changes only on enabled frames. There is
at least one toggle per settled half-period. After every emission,
the next enabled frame starts with that emitted value. -/
namespace Rule30.WriteChain.Select.Bank.Latch
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
open Quartet (Source)
open Response (Live)
attribute [local irreducible] Carrier.ray

variable {x : Row} {s j p t u : Nat}

theorem requires (e : toggle x j t=true) : request x j t=true :=
  (Bool.and_eq_true _ _).mp e |>.1

theorem silent (h : Source x s j p) (l : s≤t) (b : t≤u)
    (a : ∀r,t≤r → r<u → toggle x j r=false) :
    state x j u=state x j t := by
  induction b with
  | refl => rfl
  | step d ih =>
    rename_i v
    have dv : t≤v := d
    rw [clock h (t:=v) (Nat.le_trans l dv),a _ dv (by omega),Bool.xor_false]
    exact ih fun _ c f => a _ c (by omega)

theorem changes (h : Live x s j p) (l : s+p≤t) :
    ∃v,t≤v ∧ v<t+p ∧ toggle x j v=true := by
  apply Classical.byContradiction
  intro bad
  have y := silent (j:=j) h.active (by omega : s≤t) (Nat.le_add_right t p)
    (fun v a b => (show ∀x : Bool,x≠true → x=false by decide) _ (fun c => bad ⟨v,a,b,c⟩))
  rw [flips h l] at y
  exact (show ∀a : Bool,(!a)≠a by decide) _ y

theorem pause (h : Source x s j p) (l : s≤t) (e : request x j t=true) :
    request x j (t+1)=false := by
  rw [sense h l] at e
  rw [sense h (by omega),Relay.modeStep h l,e]
  simp

def Transfer (x : Row) (j t u : Nat) :=
  t+2≤u ∧ request x j u=true ∧
  (∀v,t<v → v<u → request x j v=false) ∧
  (∀v,t<v → v≤u → state x j v=state x j (t+1)) ∧
  Relay.Fire x j (t+1) (state x j u ^^ pin t) ∧
  state x j (u+1)=(state x j u ^^ toggle x j u) ∧
  Relay.Fire x j (u+1) (state x j (u+1) ^^ pin u)

theorem earliest {v : Nat} (a : t<v) (e : request x j v=true) :
    ∃u,t<u ∧ request x j u=true ∧ u≤v ∧
      ∀w,t<w → w<u → request x j w=false := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
    by_cases g : ∃w,t<w ∧ w<v ∧ request x j w=true
    · obtain ⟨w,f,b,d⟩ := g
      obtain ⟨u,l,c,r,m⟩ := ih _ b f d
      exact ⟨u,l,c,by omega,m⟩
    refine ⟨v,a,e,Nat.le_refl _,fun w r b => ?_⟩
    cases d : request x j w
    · rfl
    exact False.elim (g ⟨w,r,b,d⟩)

theorem fresh (h : Live x s j p) (l : s+p≤t) (e : request x j t=true) :
    ∃u,u≤t+p ∧ Transfer x j t u := by
  obtain ⟨v,r,n,d⟩ := changes h (t:=t+1) (by omega)
  obtain ⟨u,b,f,a,g⟩ := earliest (t:=t) r (requires d)
  have c : u≠t+1 := by
    intro z
    rw [z,pause h.active (by omega) e] at f
    contradiction
  have q (w : Nat) (y : t<w) (z : w≤u) : state x j w=state x j (t+1) := by
    apply silent h.active (by omega) y
    intro i a b
    rw [toggle,pulse,←request,g i a (by omega),Bool.false_and]
  refine ⟨u,by omega,by omega,f,g,q,?_,clock h.active (by omega),
    (issued h.active (by omega) f).2.2⟩
  rw [q u b (Nat.le_refl _)]
  exact (issued h.active (by omega) e).2.2

end Rule30.WriteChain.Select.Bank.Latch
