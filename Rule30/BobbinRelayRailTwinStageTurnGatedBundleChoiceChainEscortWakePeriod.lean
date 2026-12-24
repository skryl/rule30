import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeStream

/-!
Given any proposed period bound, one fixed two-cell path breaks every period up to that bound in every sufficiently long interval.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Wake
open Two.Residue (Machine)
open Balanced (Room bank scale beat linePort bounded payment Active)
open Flow.Paths (Point tap localStep)
open Junction (repeatable invoice)
open Spine (Growing)

variable {M : Machine} {x : Row} {G i p n L : Nat}

def span (G d L n : Nat) := L+duration G d*(n+1)

theorem window (h : Room M G) (f : Active x M G i) (u : 0<p) (b : p≤n)
    (l : widthAt G M.d n≤L) (s : Nat) :
    let v := sensor x G M.d i L
    ∃t,s≤t ∧ t+p≤s+span G M.d L n ∧ v t≠v (t+p) := by
  intro v
  let T := duration G M.d
  let k := s/T+1
  have a := Nat.mod_add_div s T
  have m := Nat.mod_lt s (show 0<T from (stride h).1)
  have r : s<T*k ∧ T*k≤s+T := by dsimp only [k];rw [Nat.mul_succ T (s/T)];omega
  obtain ⟨t,z,q⟩ := collect h f u (Nat.le_trans (larger G M.d b) l) k
  rw [Nat.mul_add (duration G M.d) k p] at q
  apply Classical.byContradiction
  intro e
  have same (j : Nat) (y : j≤T) : v (T*k+t)=v (T*k+j*p+t) := by
    induction j with
    | zero => rw [Nat.zero_mul,Nat.add_zero]
    | succ j ih =>
      have g := Nat.mul_le_mul y b
      rw [Nat.succ_mul j p] at g ⊢
      rw [ih (by omega),show T*k+(j*p+p)+t=T*k+j*p+t+p by omega]
      apply Classical.byContradiction
      intro y
      apply e
      refine ⟨T*k+j*p+t,by omega,?_,y⟩
      change _≤s+(L+T*(n+1))
      rw [Nat.mul_succ T n];omega
  exact q (same T (Nat.le_refl _))

theorem lasting (h : Room M G) (f : Active x M G i) (u : 0<p) (b : p≤n)
    (l : widthAt G M.d n≤L) :
    ¬∃s,∀t≥s,sensor x G M.d i L t=sensor x G M.d i L (t+p) := by
  rintro ⟨s,v⟩
  obtain ⟨t,a,_,e⟩ := window h f u b l s
  exact e (v t a)

theorem separate (h : Room M G) (f : repeatable x M G i) (m : Nat)
    (u : 0<p) (b : p≤n) (l : widthAt G M.d ((M.d+1)*n)≤L) :
    chunk x G M.d (M.d*i) L (epoch M.d i m) ≠
      chunk x G M.d (M.d*i) L (epoch M.d i (m+M.d*p)) := by
  rw [later M.pos]
  exact sharp h f (Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.succ_pos _) u))
    (Nat.add_le_add_left (Nat.mul_le_mul_left (M.d+1) b) _) l

end Escort.Wake

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
