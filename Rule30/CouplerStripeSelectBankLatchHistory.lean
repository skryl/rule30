import Rule30.CouplerStripeSelectBankLatchFrame

/-! Past commands supply all the current logical values.
On an enabled frame the previous command has already reached its
two physical copies by this frame. -/
namespace Rule30.WriteChain.Select.Bank.Latch
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
open Response (Live)
attribute [local irreducible] Carrier.ray

def Previous (x : Row) (j p t : Nat) (r : Bool) :=
  ∃u, u<t ∧ t≤u+p ∧ request x j u=true ∧
    (∀v,u<v → v<t → request x j v=false) ∧
    (∀v,u<v → v≤t → state x j v=r) ∧
    Relay.Fire x j (u+1) (r ^^ pin u) ∧
    (request x j t=true → u+3≤t+1)

variable {x : Row} {s j p t v : Nat}

theorem latest (l : v<t) (d : request x j v=true) :
    ∃u,v≤u ∧ u<t ∧ request x j u=true ∧
      ∀i,u<i → i<t → request x j i=false := by
  induction t with
  | zero => omega
  | succ t ih =>
    cases b : request x j t
    · have g : v<t := by
        by_cases a : v=t
        · rw [a,b] at d
          contradiction
        omega
      obtain ⟨u,a,c,e,f⟩ := ih g
      refine ⟨u,a,by omega,e,fun i y z => ?_⟩
      by_cases h : i=t
      · rwa [h]
      exact f i y (by omega)
    exact ⟨t,by omega,by omega,b,fun _ _ _ => by omega⟩

theorem previous (h : Live x s j p) (l : s+p+p≤t) :
    Previous x j p t (state x j t) := by
  obtain ⟨v,a,b,d⟩ := changes h (t:=t-p) (by omega)
  obtain ⟨u,e,c,k,g⟩ := latest (v:=v) (t:=t) (by omega) (requires d)
  have m (i : Nat) (f : u<i) (z : i≤t) : state x j i=state x j (u+1) := by
    apply silent h.active (by omega) f
    intro r y b
    rw [toggle,pulse,←request,g r y (by omega),Bool.false_and]
  refine ⟨u,c,by omega,k,g,fun i f z => (m i f z).trans (m t c (by omega)).symm,?_,?_⟩
  · rw [m t c (by omega)]
    exact (issued h.active (by omega) k).2.2
  intro y
  have a : t≠u+1 := by
    intro k'
    rw [k',pause h.active (by omega) k] at y
    contradiction
  omega

end Rule30.WriteChain.Select.Bank.Latch
