import Rule30.CouplerStripeFlowMergeCycle

/-! Pick an arbitrarily deep returning write and a number of
successive visits. A finite patch connects them to one permanent
continuation. The whole finite merger and both timing words recur
indefinitely on the same launch. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Flow.Merge
open Switch.Register (right Shared)
open Coupler.Stripe (Alt Gate)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (Cycle)

def RunBlock (x : Row) (i : Int) (t u n d e : Nat) (w f : Nat → Bool) :=
  Fits x 31 i t d w ∧ Together x 31 i t u n ∧ Fits x 31 (site i n) (date x 31 i t n) e f

variable {x : Row} {i : Int} {t u n d e p : Nat} {w f : Nat → Bool}

theorem RunBlock.again (h : RunBlock x i t u n d e w f) (l : d<n)
    (c : Cycle x (i+1) p) (q : Nat) :
    let s := p*(2^(n+e)*q)
    RunBlock x i (s+t) (s+u) n d e w f := by
  have v := cycle c (n+e) q
  have r : site i (n+e)+1≤site i n+2 := by unfold site;omega
  refine ⟨shiftFits v (by unfold site;omega) h.1,h.2.1.shift v r,?_⟩
  dsimp only
  rw [shiftDate v r]
  exact shiftFits v (by unfold site;omega) h.2.2

theorem shiftedLaunch (m k : Nat) (a : Bool) (b v : Nat) :
    launch m k a (b+v)=4*Depth.period m*b+launch m k a v := by
  unfold launch begin Depth.date
  rw [Nat.mul_add]
  omega

theorem firstLaunch (m k : Nat) (a : Bool) (b : Nat) :
    launch m k a 0≤launch m k a b := by
  unfold launch begin Depth.date
  rw [Nat.mul_zero]
  omega

theorem recurring (p : Bool) (r : Nat) :
    ∃m k a b,r<k ∧ ∀(v d e : Nat) (w f : Nat → Bool),∃y n,d<n ∧
      Patch y (Depth.base p) (Depth.slot k) (n+e) ∧ Returns y p m k a b ∧
      ∀q : Nat,
        let s := 2^(n+e)*q
        RunBlock y (Depth.slot k) (launch m k a s) (launch m k a (s+v)) n d e w f := by
  obtain ⟨k,a,l,u,g⟩ := Depth.large p (r+2)
  let m := 2*(r+2)
  refine ⟨m,k,a,Depth.label p m k,by omega,?_⟩
  intro v d e w f
  have z := negative k
  obtain ⟨y,n,h,b,c,j,o⟩ := combine (i:=Depth.slot k) (beacon p) (by omega) (firstLaunch m k a v) d e w f
  have repeatAt := Depth.repeatAt u g (Or.inl (by omega)) (outside b)
  refine ⟨y,n,h,b,returns repeatAt b,?_⟩
  intro q
  let s := 2^(n+e)*q
  have block : RunBlock y (Depth.slot k) (launch m k a 0) (launch m k a v) n d e w f :=
    ⟨c,j,o⟩
  have out := block.again h (patched (Depth.alignment g) (outside b)) q
  change RunBlock y (Depth.slot k) (launch m k a s) (launch m k a (s+v)) n d e w f
  rw [shiftedLaunch m k a s v,show launch m k a s=4*Depth.period m*s+launch m k a 0 by
    simpa using shiftedLaunch m k a s 0]
  exact out

end Rule30.WriteChain.Select.Bank.Vote.Flow.Merge
