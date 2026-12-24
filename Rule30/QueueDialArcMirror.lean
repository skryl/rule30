import Rule30.QueueDialArcPeak

/-! One external marker leaves the fixed left endpoint at unit
speed west. At the selected record it reverses on that same tick.
The first return erases it. Its position stays within the physical
cone. Reversal is a simultaneous whole-row operation. -/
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

def first (x : Row) (s t : Nat) :=
  s≤t ∧ record x t ∧ ∀r,s≤r → r<t → ¬record x r

theorem firstRecord (w : Word) (s t : Nat) (l : 0<s) :
    first (seed w) s t ↔ Orbit.first root s t := by
  constructor
  · rintro ⟨a,g,e⟩
    exact ⟨a,(equivalent w t (by omega)).mp g,
      fun r h f y => e r h f ((equivalent w r (by omega)).mpr y)⟩
  rintro ⟨a,g,e⟩
  exact ⟨a,(equivalent w t (by omega)).mpr g,
    fun r h f y => e r h f ((equivalent w r (by omega)).mp y)⟩

def site (s b t : Nat) : Int :=
  if t≤b then ↑s-↑t else ↑s-↑b+↑t-↑b

def home (s b u : Nat) :=
  s≤b ∧ b≤u ∧ site s b u=0 ∧ ∀r,b≤r → r<u → site s b r<0

theorem travel (s b t : Nat) :
    site s b (t+1)=site s b t+(if t<b then -1 else 1) := by
  unfold site;split <;> split <;> split <;> omega

theorem returns (s b u : Nat) : home s b u ↔ s≤b ∧ s+u=2*b := by
  unfold home site
  constructor
  · rintro ⟨h,l,e,_⟩;split at e <;> omega
  rintro ⟨h,g⟩
  exact ⟨h,by omega,by split <;> omega,fun r l y => by split <;> omega⟩

theorem collision (s b u : Nat) : home s b u ↔ Orbit.echo s b u := by
  rw [returns,Orbit.reflect]

theorem contained (s b u : Nat) (g : home s b u) (t : Nat) (l : s≤t) (h : t≤u) :
    -↑t≤site s b t ∧ site s b t≤0 := by
  rw [returns] at g
  unfold site;split <;> omega

def push (x : Row) (s : Nat) (a b : Bool) (u : Nat) :=
  if a then
    ∃q,first x (s+1) q ∧ (if b then first x (q+1) u else home s q u)
  else
    ∃r q h z,first x s r ∧ first x (r+1) q ∧ first x (q+1) h ∧
      home s (if b then r else q) z ∧ home z h u

theorem sameBurst (w : Word) (s : Nat) (a b : Bool) (t : Nat) (l : 0<s)
    (h : a=true ↔ Orbit.answer (Orbit.packet root s)=none) :
    push (seed w) s a b t ↔ Orbit.burst root s b t := by
  have e (q t : Nat) := firstRecord w (q+1) t (by omega)
  simp only [push,Orbit.burst,h,e,firstRecord w s _ l,collision]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Arc
