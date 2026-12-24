import Rule30.QueueDialAnchorResult

/-! Every comparison here uses one ordinary row. Retain the locations of
all first differences already encountered. The current row updates this
set after the command has selected its return test. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Glint
open Pulse (Word)
open Gong (release)
open Ruler (frame)
local notation "seed" => Anchor.seed
local notation "depth" => Anchor.depth
local notation "root" => Beacon.code.row []
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 650000

def cell (x : Row) (t z : Nat) := frame x t (-↑z)

def change (x : Row) (t z : Nat) := cell x t z != cell x 0 z

def flash (x : Row) (t z : Nat) :=
  change x t z && !(List.range z).any (change x t)

def bank (x : Row) (z : Nat) : Nat → Bool
  | 0 => false
  | t+1 => bank x z t || flash x t z

def color (x : Row) (t : Nat) : Nat → Nat
  | 0 => 0
  | z+1 => if bank x z t then (color x t z+1)%3 else color x t z

def read (x : Row) (t z : Nat) :=
  Orbit.answer (decide (color x t z=0),!bank x z t)

theorem first (x : Row) (t z : Nat) :
    flash x t z=true ↔ change x t z=true ∧ ∀r<z,change x t r≠true := by
  rw [flash,Bool.and_eq_true,(show ∀b : Bool,(!b)=true ↔ b≠true by decide),ne_eq,
    List.any_eq_true]
  simp only [List.mem_range,not_exists,not_and]

variable (w : Word)

theorem detects (t i k : Nat) (g : t=2^i*(2*k+1)) (z : Nat) :
    flash (seed w) t z=true ↔ z=depth w i := by
  have p := Anchor.timing w t i k g 0
  rw [Ruler.origin] at p
  have h : change (seed w) t (depth w i)=true := by
    simp only [change,cell,bne_iff_ne];exact p.1
  have l (r : Nat) (e : change (seed w) t r=true) : depth w i≤r := by
    simp only [change,cell,bne_iff_ne] at e
    exact Nat.le_of_not_gt (fun y => e (p.2 _ (by omega)))
  rw [first]
  constructor
  · rintro ⟨e,n⟩
    exact Nat.le_antisymm (Nat.le_of_not_gt fun y => n _ y h) (l z e)
  rintro rfl
  exact ⟨h,fun r j e => Nat.not_le.mpr j (l _ e)⟩

theorem coincides (t z : Nat) :
    flash (seed w) t z=Anchor.flash (seed w) t z := by
  by_cases e : t=0
  · subst t;simp [flash,change,Bool.eq_false_iff.mpr (Anchor.quiet (seed w) z)]
  obtain ⟨i,k,h⟩ := Ruler.decompose t (by omega)
  exact Bool.eq_iff_iff.mpr ((detects w t i k h z).trans (Anchor.emits w t i k h z).symm)

theorem shared (z t : Nat) : bank (seed w) z t=Anchor.past (seed w) z t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [bank,Anchor.past,ih,coincides]

theorem counts (t z : Nat) : color (seed w) t z=Anchor.color (seed w) t z := by
  induction z with
  | zero => rfl
  | succ z ih => rw [color,Anchor.color,ih,shared]

theorem listed (i t : Nat) : bank (seed w) (depth w i) t=true ↔ 2^i<t := by
  rw [shared]
  refine ⟨?_,Anchor.lit w t i⟩
  intro g
  obtain ⟨a,h,e⟩ := (Anchor.stored ..).mp g
  by_cases z : a=0
  · subst a;exact False.elim (Anchor.quiet _ _ e)
  obtain ⟨j,k,p⟩ := Ruler.decompose a (by omega)
  have v := (Anchor.emits w a j k p _).mp e
  rcases Nat.lt_trichotomy i j with y|y|y
  · have := Anchor.ordered w y;omega
  · subst j
    exact Nat.lt_of_le_of_lt (by rw [p];exact Nat.le_mul_of_pos_right _ (by omega)) h
  have := Anchor.ordered w y;omega

theorem positions (t z : Nat) :
    bank (seed w) z t=true ↔ ∃i,2^i<t ∧ z=depth w i := by
  constructor
  · intro h
    obtain ⟨i,rfl⟩ := Anchor.positions w t z ((shared ..) ▸ h)
    exact ⟨i,(listed ..).mp h,rfl⟩
  rintro ⟨i,l,rfl⟩
  exact (listed ..).mpr l

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Glint
