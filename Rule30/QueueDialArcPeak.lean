import Rule30.QueueDialGlintResult

/-! A single high-water mark suffices for first visits. Zero is
the initial sentinel. After a difference at z, retain the larger
of the old mark and the position just beyond z. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Arc
open Pulse (Word)
open Gong (release)
open Ruler (frame)
local notation "seed" => Anchor.seed
local notation "depth" => Anchor.depth
local notation "root" => Beacon.code.row []
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 650000

open Glint (flash bank)

def peak (x : Row) (t m : Nat) :=
  (m=0 ∨ ∃z,bank x z t=true ∧ m=z+1) ∧ ∀z,bank x z t=true → z<m

def register (x : Row) : Nat → Nat → Prop
  | 0,m => m=0
  | s+1,m => ∃q z,register x s q ∧ flash x (s+1) z=true ∧ m=max q (z+1)

def record (x : Row) (t : Nat) :=
  ∃m z,register x (t-1) m ∧ flash x t z=true ∧ m≤z

theorem unique (x : Row) (t m n : Nat) (f : peak x t m) (g : peak x t n) : m=n := by
  have h (r s : Nat) (p : peak x t r) (q : peak x t s) : r≤s := by
    rcases p.1 with e|⟨z,h,e⟩
    · omega
    have := q.2 z h;omega
  exact Nat.le_antisymm (h _ _ f g) (h _ _ g f)

theorem initial (x : Row) : peak x 1 0 := by
  refine ⟨.inl rfl,?_⟩
  intro z h
  simp [bank,flash,Glint.change] at h

theorem one (x : Row) (t z r : Nat) (g : flash x t z=true) (f : flash x t r=true) :
    z=r := by
  obtain ⟨a,b⟩ := (Glint.first ..).mp g
  obtain ⟨c,d⟩ := (Glint.first ..).mp f
  exact Nat.le_antisymm (Nat.le_of_not_gt fun y => b _ y c)
    (Nat.le_of_not_gt fun y => d _ y a)

theorem update (x : Row) (t z m : Nat) (h : peak x t m) (e : flash x t z=true) :
    peak x (t+1) (max m (z+1)) := by
  constructor
  · by_cases g : m≤z+1
    · exact .inr ⟨z,by rw [bank,e];simp,by omega⟩
    rcases h.1 with a|⟨r,f,k⟩
    · omega
    exact .inr ⟨r,by rw [bank,f];simp,by omega⟩
  intro r l
  rw [bank,Bool.or_eq_true] at l
  rcases l with l|l
  · have := h.2 r l;omega
  have := one _ _ _ _ l e;omega

theorem stored (x : Row) (t m : Nat) (h : register x t m) : peak x (t+1) m := by
  induction t generalizing m with
  | zero => rw [register] at h;subst m;exact initial x
  | succ t ih =>
    obtain ⟨q,z,g,f,rfl⟩ := h
    exact update _ _ _ _ (ih q g) f

theorem reads (x : Row) (t z m : Nat) (h : register x (t-1) m) (e : flash x t z=true) :
    record x t ↔ m≤z := by
  constructor
  · rintro ⟨a,r,g,f,l⟩
    rw [unique _ _ _ _ (stored _ _ _ h) (stored _ _ _ g),one _ _ _ _ e f];exact l
  exact fun l => ⟨_,_,h,e,l⟩

variable (w : Word)

theorem ready (t : Nat) : ∃m,register (seed w) t m := by
  induction t with
  | zero => exact ⟨0,rfl⟩
  | succ t ih =>
    obtain ⟨q,h⟩ := ih
    obtain ⟨i,k,g⟩ := Ruler.decompose (t+1) (by omega)
    exact ⟨_,q,_,h,(Glint.detects w _ _ _ g _).mpr rfl,rfl⟩

theorem fresh (t i k : Nat) (g : t=2^i*(2*k+1)) : record (seed w) t ↔ k=0 := by
  have l : 0<t := by rw [g];exact Nat.mul_pos (Nat.two_pow_pos _) (by omega)
  obtain ⟨m,state⟩ := ready w (t-1)
  have h := stored _ _ _ state
  rw [show t-1+1=t by omega] at h
  rw [reads _ _ _ m state ((Glint.detects w _ i k g _).mpr rfl)]
  constructor
  · intro p
    by_cases e : k=0
    · exact e
    have y : 2^i<t := by
      rw [g]
      have := Nat.mul_lt_mul_of_pos_left (show 1<2*k+1 by omega) (Nat.two_pow_pos i)
      rwa [Nat.mul_one] at this
    have := h.2 _ ((Glint.listed ..).mpr y);omega
  rintro rfl
  rcases h.1 with e|⟨z,f,rfl⟩
  · omega
  obtain ⟨j,y,rfl⟩ := (Glint.positions ..).mp f
  rw [g,show 2*0+1=1 from rfl,Nat.mul_one] at y
  exact Anchor.ordered w (Nat.lt_of_not_ge (fun a =>
    Nat.not_le.mpr y (Nat.pow_le_pow_right (by decide) a)))

theorem equivalent (t : Nat) (l : 0<t) :
    record (seed w) t ↔ Orbit.record root t := by
  obtain ⟨i,k,g⟩ := Ruler.decompose t l
  rw [fresh _ _ _ _ g,Orbit.record,Orbit.packets t i k g,decide_eq_true_eq]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Arc
