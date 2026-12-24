import Rule30.QueueDialGlintSearch

/-! A bank of i earlier discrepancy rays suffices for the period
2^i. Compare only these cells with their values at the start of
the wait. A small countdown advances on strict positive returns
of all saved bits. -/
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

abbrev Mask := Nat → Prop

def allRays (x : Row) (s : Nat) : Mask := fun z => bank x z s=true

def before (x : Row) (s r : Nat) : Mask := fun z => bank x z s=true ∧ z<r

def bundle (w : Word) (i : Nat) : Mask := fun z => ∃j,j<i ∧ z=depth w j

def same (x : Row) (m : Mask) (s t : Nat) :=
  ∀z,m z → cell x t z=cell x s z

def next (x : Row) (m : Mask) (s t : Nat) :=
  s<t ∧ same x m s t ∧ ∀u,s<u → u<t → ¬same x m s u

def wait (x : Row) (m : Mask) : Nat → Nat → Nat → Prop
  | 0,s,t => t=s
  | k+1,s,t => ∃u,next x m s u ∧ wait x m k u t

variable (w : Word)

theorem front (i s : Nat) (p : 2^i≤s) :
    before (seed w) s (depth w i)=bundle w i := by
  funext z
  apply propext
  rw [before,bundle,positions]
  constructor
  · rintro ⟨⟨j,g,rfl⟩,h⟩
    refine ⟨j,?_,rfl⟩
    rcases Nat.lt_trichotomy j i with f|f|f
    · exact f
    · subst j;omega
    have := Anchor.ordered w f;omega
  rintro ⟨j,h,rfl⟩
  have y : 2^(j+1)≤2^i := Nat.pow_le_pow_right (by decide) h
  rw [Nat.pow_succ] at y
  have := Nat.two_pow_pos j
  exact ⟨⟨j,by omega,rfl⟩,Anchor.ordered w h⟩

theorem rear (i s : Nat) (l : 2^i<2*s) (e : s≤2^i) :
    allRays (seed w) s=bundle w i := by
  funext z
  apply propext
  rw [allRays,bundle,positions]
  constructor
  · rintro ⟨j,p,rfl⟩
    exact ⟨j,Nat.lt_of_not_ge (fun h => Nat.not_le.mpr p
      (Nat.le_trans e (Nat.pow_le_pow_right (by decide) h))),rfl⟩
  rintro ⟨j,h,rfl⟩
  have y : 2^(j+1)≤2^i := Nat.pow_le_pow_right (by decide) h
  rw [Nat.pow_succ] at y
  exact ⟨j,by omega,rfl⟩

theorem offset (s d i k : Nat) (g : d=2^i*(2*k+1)) :
    cell (seed w) (s+d) (depth w i)≠cell (seed w) s (depth w i) ∧
    ∀z<depth w i,cell (seed w) (s+d) z=cell (seed w) s z := by
  have h := Anchor.timing w d i k g s
  rw [←Ruler.add,Nat.add_comm d] at h
  exact ⟨h.1,fun _ e => h.2 _ (by omega)⟩

theorem positive (s i : Nat) : next (seed w) (bundle w i) s (s+2^i) := by
  refine ⟨by have := Nat.two_pow_pos i;omega,?_,?_⟩
  · rintro z ⟨j,h,rfl⟩
    exact (offset w s (2^i) i 0 (by simp)).2 _ (Anchor.ordered w h)
  intro u l f h
  obtain ⟨j,k,g⟩ := Ruler.decompose (u-s) (by omega)
  have e : 2^j≤u-s := by rw [g];exact Nat.le_mul_of_pos_right _ (by omega)
  have p : j<i := Nat.lt_of_not_ge (fun y =>
    Nat.not_le.mpr (by omega : u-s<2^i) (Nat.le_trans (Nat.pow_le_pow_right (by decide) y) e))
  have y := (offset w s _ j k g).1
  rw [show s+(u-s)=u by omega] at y
  exact y (h _ ⟨j,p,rfl⟩)

theorem period (s t i : Nat) :
    next (seed w) (bundle w i) s t ↔ t=s+2^i := by
  have p := positive w s i
  constructor
  · intro g
    exact Nat.le_antisymm
      (Nat.le_of_not_gt fun h => g.2.2 _ p.1 h p.2.1)
      (Nat.le_of_not_gt fun h => p.2.2 _ g.1 h g.2.1)
  rintro rfl;exact p

theorem waits (i k s t : Nat) :
    wait (seed w) (bundle w i) k s t ↔ t=s+2^i*k := by
  induction k generalizing s with
  | zero => simp [wait]
  | succ k ih =>
    simp only [wait,period,ih,Nat.mul_succ]
    constructor
    · rintro ⟨u,rfl,e⟩;omega
    exact fun h => ⟨_,rfl,by omega⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Glint
