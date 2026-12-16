import Rule30.CopperGuardPauseWord

/-!
Partition the physical observation at the unshifted master holds.
Within each sufficiently late block exactly one physical hold
occurs. It is A ticks into the block where A is the master offset.
-/
namespace Rule30.Copper.GuardPause
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Ruler (frame)
open CTS (Program)
open DoubleRelay.Bobbin.Track.Retry
open Rail (lag block site record)
open GuardSuffix (Sensor Filter Entry Solves path Hit Meets)
set_option maxRecDepth 8192
set_option Elab.async false
open GuardRail (view shift base Next Often Run states promote)

variable (p : Program) (w : Word)

def hold : Nat → Bool
  | 0 => false
  | t+1 => decide (site p (t+1)=site p t)
def atBlock (k : Nat) := block p k-shift p w
def width (k : Nat) := block p (k+1)-block p k
def begin (r n : Nat) := 4*shift p w+2*r+2*n+8

theorem stamped (t : Nat) : hold p t=true ↔ ∃k,t=block p (k+1) := by
  cases t with
  | zero =>
    simp only [hold,Bool.false_eq_true,false_iff]
    rintro ⟨k,e⟩
    have := Rail.positive p (k+1);omega
  | succ t => rw [hold,decide_eq_true_eq,Rail.holds]

theorem length (k : Nat) : block p k+width p k=block p (k+1) :=
  Nat.add_sub_of_le (Nat.le_of_lt (Rail.increasing p (by omega)))

variable {p w} {r n k u : Nat}
theorem lower (h : begin p w r n≤k) :
    GuardRail.cutoff p w r≤atBlock p w k ∧
    shift p w+atBlock p w k=block p k ∧
    shift p w+1+n≤width p k := by
  let i := 4*shift p w+2*r+6
  have g := Rail.positive p i
  have e := Rail.grows p i
  have a := Rail.increasing p (show i+1<k by unfold i begin at *;omega)
  have b := Rail.grows p k
  have c := Rail.positive p k
  unfold GuardRail.cutoff atBlock width
  unfold i begin at *
  omega

theorem next (h : begin p w r n≤k) :
    atBlock p w k+width p k=atBlock p w (k+1) := by
  have b := (lower h).2.1
  have d := (lower (show begin p w r n≤k+1 by omega)).2.1
  have f := length p k
  omega

theorem unique (h : begin p w r n≤k) (l : u<width p k) :
    hold p (atBlock p w k+u)=decide (u=shift p w) := by
  have z := (lower h).2.1
  have d := length p k
  have a : 0<k ∧ shift p w<k := by unfold begin at h;omega
  apply Bool.eq_iff_iff.mpr
  rw [stamped,decide_eq_true_eq]
  constructor
  · rintro ⟨j,e⟩
    rcases Nat.lt_trichotomy (j+1) k with v|v|v
    · have : block p (j+1)≤block p (k-1) := by
        by_cases q : j+1=k-1
        · rw [q];exact Nat.le_refl _
        exact Nat.le_of_lt (Rail.increasing p (by omega))
      have q := Rail.positive p (k-1)
      have r := Rail.grows p (k-1)
      rw [Nat.sub_add_cancel a.1] at r
      omega
    · rw [v] at e;omega
    have t : block p (k+1)≤block p (j+1) := by
      by_cases q : k+1=j+1
      · rw [q];exact Nat.le_refl _
      exact Nat.le_of_lt (Rail.increasing p (by omega))
    omega
  intro g
  refine ⟨k-1,?_⟩
  rw [Nat.sub_add_cancel a.1]
  omega

end Rule30.Copper.GuardPause
