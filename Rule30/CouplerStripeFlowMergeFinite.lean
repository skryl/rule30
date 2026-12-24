import Rule30.CouplerStripeFlowMergeShorten

/-! Keep just the guards through the meeting. All intermediate launch
dates are squeezed between the two extreme arrivals. Every still
deeper initial cell is free for the continuation. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Flow.Merge
open Switch.Register (right Shared)
open Coupler.Stripe (Alt Gate)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def Together (x : Row) (j i : Int) (t u n : Nat) :=
  ∀v : Nat,t≤v → v≤u → date x j i v n=date x j i t n

variable {x y : Row} {j i : Int} {t u n : Nat}

theorem Together.later (p : Together x j i t u n) (m : Nat) :
    Together x j i t u (n+m) := by
  intro v l h
  rw [cascade,cascade x j i t,p v l h]

theorem Together.extend (p : Together x j i t u n) (s : Shared (site i n+2) y x) :
    Together y j i t u n := by
  intro v l h
  rw [equalDate s _ _ _ (Int.le_refl _),equalDate s j t n (Int.le_refl _),p v l h]

theorem across (h : Beacon x j) (l : i+1<j) (e : date x j i t n=date x j i u n) :
    Together x j i t u n := by
  intro v p q
  exact Nat.le_antisymm (Nat.le_trans (ordered h l q n) (Nat.le_of_eq e.symm)) (ordered h l p n)

theorem clip (s : Shared (i+2) y x) (n : Nat) :
    ∃w,Patch w x (i+1) n ∧ Shared (site i n+2) w y := by
  refine ⟨fun r => if r≤site (i+1) n then x r else y r,?_,?_⟩
  · intro r e
    dsimp only
    split
    · rfl
    exact s _ (by omega)
  intro r e
  dsimp only
  rw [if_neg (by unfold site at *;omega)]

theorem finite (h : Beacon x j) (l : i+1<j) (p : t≤u) :
    ∃y n,Patch y x (i+1) n ∧ Together y j i t u n := by
  obtain ⟨y,n,s,d⟩ := converge h l t (u-t)
  rw [Nat.add_sub_of_le p] at d
  obtain ⟨z,b,r⟩ := clip s n
  exact ⟨z,n,b,(across (inherits h s (by omega)) l d).extend r⟩

theorem protect (h : Beacon x j) (l : i+1<j) (p : t≤u) (k : Nat) :
    ∃y n,Patch y x (site i k+1) n ∧ Together y j i t u (k+n) := by
  obtain ⟨y,n,b,r⟩ := finite h (i:=site i k) (by unfold site;omega) (ordered h l p k)
  have s : Shared (site i k+2) y x := by
    rw [show site i k+2=site i k+1+1 by omega]
    exact outside b
  have g := inherits h s (by unfold site;omega)
  refine ⟨y,n,b,across g l ?_⟩
  rw [cascade,cascade y j i u,equalDate s _ _ _ (Int.le_refl _),
    equalDate s j u k (Int.le_refl _)]
  exact (r _ (ordered h l p k) (Nat.le_refl _)).symm

end Rule30.WriteChain.Select.Bank.Vote.Flow.Merge
