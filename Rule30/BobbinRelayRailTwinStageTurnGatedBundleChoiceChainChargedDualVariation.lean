import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedDualGrowth

/-!
Equal signs force divisibility of the difference by increasing powers
of two. A strictly growing run therefore cannot repeat an entire tail
of its observed sign sequence.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Charged
open Two.Residue

namespace Dual

variable {i j a b : Nat}

theorem strip (n x : Nat) (h : 2^n ∣ 3*x) : 2^n ∣ x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    obtain ⟨k,e⟩ := h
    rw [Nat.pow_succ,Nat.mul_comm (2^n) 2,Nat.mul_assoc] at e
    have v : 2∣x := ⟨x/2,by omega⟩
    obtain ⟨y,rfl⟩ := v
    obtain ⟨m,r⟩ := ih y ⟨k,by omega⟩
    exact ⟨m,by rw [Nat.pow_succ,Nat.mul_comm (2^n) 2,Nat.mul_assoc,r]⟩

theorem levels (n : Nat) (l : i<j) (v : ∀k<n,bitAt i k=bitAt j k) : 2^n∣(j-i) := by
  induction n generalizing i j with
  | zero => simp
  | succ n ih =>
    have t := spacing l (v 0 (by omega))
    obtain ⟨q,w⟩ := ih t.1 (fun k h => v (k+1) (by omega))
    exact strip _ _ ⟨q,by rw [←t.2,w,Nat.pow_succ,Nat.mul_comm (2^n) 2,Nat.mul_assoc]⟩

/-- A finite prefix already separates any two starting values once
the power of two exceeds their distance. -/
theorem distinguish (l : i<j) (n : Nat) (e : j-i<2^n) :
    ∃k<n,bitAt i k≠bitAt j k := by
  apply Classical.byContradiction
  intro f
  have y := levels n l (fun k u => Classical.byContradiction (fun v => f ⟨k,u,v⟩))
  have w := Nat.le_of_dvd (show 0<j-i by omega) y
  omega

theorem add (i n k : Nat) : valueAt i (n+k)=valueAt (valueAt i n) k := by
  induction n generalizing i with
  | zero => rw [Nat.zero_add];rfl
  | succ n ih => rw [Nat.succ_add]; exact ih (grain.next i)

theorem minimum (l : 4≤i) (n : Nat) : i+n≤valueAt i n := by
  induction n generalizing i with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have g := rise l
    have u := ih (i:=grain.next i) (by omega)
    change i+(n+1)≤valueAt (grain.next i) n
    omega

theorem later (l : 4≤i) (h : a<b) : valueAt i a<valueAt i b := by
  have y := minimum l a
  have e := minimum (i:=valueAt i a) (by omega) (b-a)
  rw [←add,Nat.add_sub_of_le (Nat.le_of_lt h)] at e
  omega

/-- This is a statement about the signals in order of external visits.
There is no assertion about samples at a fixed site or on an arithmetic
progression of Rule 30 ticks. -/
theorem aperiodic (l : 4≤i) (h : a<b) :
    ∃k,bitAt i (a+k)≠bitAt i (b+k) := by
  have e := later l h
  obtain ⟨k,_,r⟩ := distinguish e _ Nat.lt_two_pow_self
  refine ⟨k,?_⟩
  rw [bitAt,bitAt,add,add i b]
  exact r

end Dual

end Charged

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
