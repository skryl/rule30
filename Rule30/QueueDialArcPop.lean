import Rule30.QueueDialArcMeter

/-! The record bit plus the pulse ratio distinguish all commands.
A record high also establishes that deletion leaves an empty tail.
On a low four more positive returns of the new mark complete the
deletion. A high finishes on its first return. -/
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

def flag (b : Bool) (v : Word) := decide (b=true ∧ v=[])

def pop (x : Row) (q f s z : Nat) (b a : Bool) (t : Nat) :=
  ∃u,sense x q f s z b a u ∧ Orbit.answer (b,a)=some b ∧
    wait x z (if b then 0 else 4) u t

def stop (x : Row) (q f s t : Nat) := ∃z,sense x q f s z false true t

theorem digit (n : Nat) (c : Bool) (v : Word) :
    ∃k,release (3*n) (c::v)=2^(Glint.atHead n c)*(2*k+1) ∧ (flag c v=true ↔ k=0) := by
  cases c
  · refine ⟨1+2*body v,?_,by simp [flag];omega⟩
    simp only [Glint.atHead,Bool.false_eq_true,if_false]
    rw [release,body,Nat.pow_succ,Nat.mul_assoc]
    congr 1;simp;omega
  refine ⟨body v/2,?_,?_⟩
  · simp only [Glint.atHead,if_true]
    rw [release,body,Nat.pow_add _ _ 3,Nat.mul_assoc,twice]
    congr 1;simp;omega
  cases v <;> simp [flag,body] <;> omega

variable (w : Word) {n q f : Nat}

theorem launch (h : set (seed w) n q f) (c : Bool) (v : Word)
    (z : Nat) (b a : Bool) (u : Nat) :
    sense (seed w) q f (release (3*n) (c::v)) z b a u ↔
      z=depth w (Glint.atHead n c) ∧ b=c ∧ a=flag c v ∧
        u=release (3*n) (c::v)+2^(Glint.atHead n c) := by
  obtain ⟨k,g,e⟩ := digit n c v
  have m : a=flag c v ↔ (a=true ↔ flag c v=true) := Bool.eq_iff_iff
  rw [reading w h _ _ _ g,←e,m]

theorem zero (h : set (seed w) n q f) (z : Nat) (b a : Bool) (u : Nat) :
    sense (seed w) q f (release (3*n) []) z b a u ↔
      z=depth w (Glint.atHead n false) ∧ b=false ∧ a=true ∧ u=2^(3*n)*4 := by
  have g : release (3*n) []=2^(Glint.atHead n false)*(2*0+1) := by
    simp [release,body,Glint.atHead,Nat.pow_succ]
  rw [reading w h _ _ _ g]
  simp [release,body,Glint.atHead,Nat.pow_succ];omega

theorem stopped (h : set (seed w) n q f) (v : Word) (t : Nat) :
    stop (seed w) q f (release (3*n) v) t ↔ v=[] ∧ t=2^(3*n)*4 := by
  cases v with
  | nil => simp [stop,zero w h]
  | cons c v => cases c <;> simp [stop,launch w h,flag]

theorem live (h : set (seed w) n q f) (z : Nat) (b a : Bool) (t : Nat) :
    ¬pop (seed w) q f (release (3*n) []) z b a t := by
  rintro ⟨u,e,g,_⟩
  obtain ⟨_,rfl,rfl,_⟩ := (zero w h _ _ _ _).mp e
  contradiction

theorem tail (n : Nat) (c : Bool) (v : Word) (t : Nat) :
    wait (seed w) (depth w (Glint.atHead n c)) (if c then 0 else 4)
      (release (3*n) (c::v)+2^(Glint.atHead n c)) t ↔ t=release (3*(n+1)) v := by
  obtain ⟨k,g⟩ := Glint.index n c v
  have l : 2^(Glint.atHead n c)∣release (3*n) (c::v) := ⟨_,g⟩
  rw [counts (marked w _) _ _ _ (Nat.dvd_add l (Nat.dvd_refl _)),Nat.mul_succ 3 n,
    ←Gauge.gap _ c,power]
  cases c <;> simp [rate] <;> omega

theorem popped (h : set (seed w) n q f) (c : Bool) (v : Word)
    (z : Nat) (b a : Bool) (t : Nat) :
    pop (seed w) q f (release (3*n) (c::v)) z b a t ↔
      z=depth w (Glint.atHead n c) ∧ b=c ∧ a=flag c v ∧ t=release (3*(n+1)) v := by
  constructor
  · rintro ⟨u,e,_,g⟩
    obtain ⟨rfl,rfl,rfl,rfl⟩ := (launch w h _ _ _ _ _ _).mp e
    exact ⟨rfl,rfl,rfl,(tail ..).mp g⟩
  rintro ⟨rfl,rfl,rfl,g⟩
  exact ⟨_,(launch w h _ _ _ _ _ _).mpr ⟨rfl,rfl,rfl,rfl⟩,
    by cases c <;> simp [Orbit.answer,flag],(tail ..).mpr g⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Arc
