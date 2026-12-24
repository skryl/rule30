import Rule30.CouplerStripeFlowMergeGap

/-! Change one initial guard and choose all later guards to exit
immediately on the late path. Under a locked gap both paths must
wait one tick and then remain stationary in physical space. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Flow.Merge
open Switch.Register (right Shared)
open Coupler.Stripe (Alt Gate)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

structure Pulse (x y : Row) (a : Int) (t : Nat) : Prop where
  east : Shared (a-↑t+1) y x
  high : Rule30.run y t a=true
  low : Dark y (a+1) (t+1)

variable {x y : Row} {i j a : Int} {t g : Nat}

theorem Pulse.kept (p : Pulse x y a t) (u : Nat) (b : Int)
    (h : a-↑t<b-↑u) : Rule30.run y u b=Rule30.run x u b := by
  have e := p.east.after u (b-↑u) (by omega)
  rwa [right,right,Int.sub_add_cancel] at e

theorem second (p : right y t (i+1)=true) (q : right y t (i+2)=true) :
    First y i t 1 := by
  refine ⟨fun u l => by rw [show u=0 by omega];exact p,?_⟩
  rw [Switch.Register.advance,p,show i+1+1=i+2 by omega,q]
  rfl

theorem pulseAt (s : Shared (i+1) y (change x (i+1))) (u : Nat)
    (p : Rule30.run x u (i+1+↑u)=false) (q : Rule30.run x u (i+1+↑u+1)=true) :
    First y i u 1 ∧ Rule30.run y u (i+1+↑u)=true := by
  have f := Switch.Register.flip (eastern x (i+1)) u
  have v : right x u (i+1)=false := by rwa [right]
  rw [v,oppositeAt] at f
  have l : right y u (i+1)=true := by
    rw [s.after _ _ (Int.le_refl _)]
    exact (show ∀a b : Bool,(a ^^ false)=(!b ^^ b) → a=true by decide) _ _ f
  have k : right y u (i+2)=true := by
    rw [s.after _ _ (by omega),(eastern x (i+1)).after _ _ (by omega),right,
      show i+2+↑u=i+1+↑u+1 by omega,q]
  exact ⟨second l k,by rwa [right] at l⟩

theorem firstExit (h : Beacon y j) (l : i+1<j) (r : First y i t 1) :
    date y j i t 1=t+2 := by
  have e : wait y j i t=1 := same (due h l _) r
  rw [date,date,site,Int.natCast_zero,Int.sub_zero,e,endAt]

theorem cover (r : First y i t 1) (q : Dark y (i+1+↑t+1) (t+2)) :
    Dark y (i+1+↑t+1) (t+1) := by
  intro u l
  by_cases e : u=t+1
  · have d := r.openAt
    rw [right,show i+1+↑(t+1:Nat)=i+1+↑t+1 by omega] at d
    rwa [e]
  exact q _ (by omega)

theorem Locked.pulse (k : Locked x j i t g) (h : Beacon x j) (l : i+1<j)
    (e : Rule30.run x t (i+1+↑t)=false) (v : Rule30.run x t (i+1+↑t+1)=true)
    (f : Rule30.run x (t+g) (i+1+↑(t+g:Nat))=false)
    (w : Rule30.run x (t+g) (i+1+↑(t+g:Nat)+1)=true) :
    ∃y,Pulse x y (i+1+↑t) t ∧ Pulse x y (i+1+↑(t+g:Nat)) (t+g) := by
  obtain ⟨y,s,q⟩ := column (change x (i+1)) i (t+g+2)
  have b : Shared (i+2) y x := fun r z =>
    (s r (by omega)).trans (eastern x (i+1) r (by omega))
  have c := inherits h b (by omega)
  obtain ⟨u,r⟩ := pulseAt s _ e v
  obtain ⟨d,m⟩ := pulseAt s _ f w
  have a := k.tail b (firstExit c l u) (by rw [firstExit c l d];omega)
  have z := a.dark c (by unfold site;omega)
    (by rw [show site i 1+1+↑(t+2+g:Nat)=i+↑(t+g+2:Nat) by unfold site;omega,
      show t+2+g=t+g+2 by omega];exact q)
  rw [show site i 1+1+↑(t+2:Nat)=i+1+↑t+1 by unfold site;omega] at z
  rw [show i+↑(t+g+2:Nat)=i+1+↑(t+g:Nat)+1 by omega] at q
  refine ⟨y,⟨?_,r,cover u z⟩,⟨?_,m,cover d q⟩⟩ <;>
    rw [Int.add_sub_cancel,show i+1+1=i+2 by omega] <;> exact b

end Rule30.WriteChain.Select.Bank.Vote.Flow.Merge
