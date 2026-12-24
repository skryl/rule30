import Rule30.CouplerStripeFlowMergeWord

/-! Two pulses would require the inverse boundary to travel one
cell per tick. Its certified speed is four. Thus some initial
extension strictly shortens any positive gap. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Flow.Merge
open Switch.Register (right Shared)
open Coupler.Stripe (Alt Gate)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {x z : Row} {a b j i : Int} {t g : Nat}

theorem Scene.impossible (s : Scene x z a b t g) : False := by
  obtain ⟨u,y,p,q,e,f⟩ := s.edges
  let w : Row := fun i => !z i
  have h : Alt w := by intro v;unfold w;rw [s.alt v]
  have l := (p.shape e h (by unfold w;rw [s.early];rfl)).gate
  have r := (q.shape f h (by unfold w;rw [s.late];rfl)).gate
  rw [Rule30.run_add] at r
  have d := (Coupler.Stripe.rewind r).first
  exact d.2 (l.first.1 _ (by have := s.width;have := s.apart;omega))

theorem shorten (h : Beacon x j) (l : i+1<j) (t : Nat) (v : 0<g) :
    ∃y n,Shared (i+2) y x ∧ date y j i (t+g) n<date y j i t n+g := by
  by_cases p : ∃y n,Shared (i+2) y x ∧ date y j i (t+g) n<date y j i t n+g
  · exact p
  have k : Locked x j i t g := fun y s n =>
    Nat.le_of_not_lt (fun u => p ⟨y,n,s,u⟩)
  obtain ⟨_,_,_,_,_,d⟩ := k.scene h l v
  exact False.elim d.impossible

theorem converge (h : Beacon x j) (l : i+1<j) (t g : Nat) :
    ∃y n,Shared (i+2) y x ∧ date y j i t n=date y j i (t+g) n := by
  induction g using Nat.strongRecOn generalizing x i t with
  | ind g ih =>
    by_cases e : g=0
    · exact ⟨x,0,fun _ _ => rfl,by rw [e,Nat.add_zero]⟩
    obtain ⟨y,n,s,p⟩ := shorten h l t (Nat.pos_of_ne_zero e)
    have c := inherits h s (by omega)
    have o := ordered c l (show t≤t+g by omega) n
    let d := date y j i (t+g) n-date y j i t n
    obtain ⟨w,m,b,u⟩ := ih d (by unfold d;omega) (i:=site i n)
      c (by unfold site;omega) (date y j i t n)
    rw [show date y j i t n+d=date y j i (t+g) n by unfold d;omega] at u
    refine ⟨w,n+m,fun r v => (b r (by unfold site;omega)).trans (s r v),?_⟩
    rw [cascade,cascade w j i (t+g),equalDate b j t n (Int.le_refl _),
      equalDate b j (t+g) n (Int.le_refl _)]
    exact u

end Rule30.WriteChain.Select.Bank.Vote.Flow.Merge
