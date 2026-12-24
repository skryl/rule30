import Rule30.CouplerStripeFlowMergePath

/-! The merger fits between two arbitrary finite timing programs.
A single finite input installs the first program, joins all paths
in the launch interval, then executes the second program on every
shared path. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Flow.Merge
open Switch.Register (right Shared)
open Coupler.Stripe (Alt Gate)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {x y z : Row} {j i : Int} {t u d n : Nat} {w : Nat → Bool}

theorem retain (f : Fits x j i t d w) (s : Shared (site i d+1) y x) :
    Fits y j i t d w := by
  intro k e
  rw [equalPause s _ _ _ (by unfold site;omega)]
  exact f k e

theorem append (p : Patch y x i d) (b : Patch z y (site i d) n) :
    Patch z x i (d+n) := by
  intro r e
  rw [b _ (by unfold site at *;omega),p _ (by unfold site at *;omega)]

theorem Together.copy (p : Together x j i t u n)
    (f : Fits x j (site i n) (date x j i t n) d w)
    (v : Nat) (l : t≤v) (r : v≤u) (k : Nat) (e : k<d) :
    pause x j i v (n+(k+1))=0 ↔ w k=true := by
  rw [pause,cascade,p v l r,
    show site i (n+(k+1))=site (site i n) (k+1) by unfold site;omega]
  exact f k e

theorem combine (h : Beacon x j) (l : i+1<j) (e : t≤u) (d m : Nat)
    (w f : Nat → Bool) :
    ∃y n,d<n ∧ Patch y x i (n+m) ∧ Fits y j i t d w ∧ Together y j i t u n ∧
      Fits y j (site i n) (date y j i t n) m f := by
  obtain ⟨a,p,r⟩ := program h l t d w
  have a' := inherits h (outside p) (by omega)
  obtain ⟨b,k,q,g⟩ := protect a' l e (d+1)
  rw [nextSite,Int.sub_add_cancel] at q
  let n := d+1+k
  have b' : Patch b x i n := by
    intro v s
    exact (append p q) v (by unfold n site at *;omega)
  have c := retain r (outside q)
  have s := inherits h (outside b') (by omega)
  obtain ⟨z,jp,jf⟩ := program (i:=site i n) s (by unfold site;omega) (date b j i t n) m f
  have a0 := outside jp
  have v : Shared (site i n+2) z b := fun _ l => a0 _ (by omega)
  refine ⟨z,n,by unfold n;omega,append b' jp,retain c ?_,g.extend v,?_⟩
  · intro a le
    exact a0 _ (by unfold site n at *;omega)
  rw [equalDate v _ _ _ (Int.le_refl _)]
  exact jf

end Rule30.WriteChain.Select.Bank.Vote.Flow.Merge
