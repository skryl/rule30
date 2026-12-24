import Rule30.QueueDialRidgeQueue

/-! One stationary command receiver, one chain of filters shared by
deletions and appends. No reflection, random access or externally
specified deadline occurs in the command transition. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Ridge
open Pulse (Word)
open Gong (release)
open Ripple (layer network history wait)
local notation "root" => Beacon.code.row []
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 650000

local notation "flow" => HiddenTile.Ivy.Fifo.line

def path (p : CTS.Program) (x : Row) (d : Nat) : Nat → Nat → Prop
  | 0,t => t=d+2
  | n+1,t =>
    ∃s b,path p x d n s ∧ Orbit.answer (Orbit.packet x s)=some b ∧
      ∃u,pop x s b u ∧ write x (production p (3*n) b) u t

variable (p : CTS.Program) (w : Word)

theorem step (n s : Nat) (b : Bool) (v : Word) (t : Nat)
    (h : Ripple.path p root (body w) n s) (g : Orbit.answer (Orbit.packet root s)=some b) :
    (∃u,pop root s b u ∧ write root v u t) ↔
    (∃u,Ripple.pop root s b u ∧ Orbit.write root v u t) := by
  obtain ⟨a,l⟩ := (Ripple.route p w n s).mp h
  have y := (Orbit.sound p w n s a l).2
  rw [y,Orbit.decode] at g
  cases k : flow p w n with
  | nil => rw [k] at g;contradiction
  | cons c z =>
    rw [k,List.head?_cons] at g
    obtain rfl := Option.some.inj g
    rw [k] at y
    rw [y]
    simp only [popped,Ripple.popped]
    constructor
    · rintro ⟨u,rfl,j⟩
      exact ⟨_,rfl,(Orbit.written _ _ _ _).mpr ((written _ _ _ _).mp j)⟩
    rintro ⟨u,rfl,j⟩
    exact ⟨_,rfl,(written _ _ _ _).mpr ((Orbit.written _ _ _ _).mp j)⟩

theorem route (n t : Nat) :
    path p root (body w) n t ↔ Ripple.path p root (body w) n t := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [path,Ripple.path]
    constructor
    · rintro ⟨s,b,h,g,y⟩
      have e := (ih s).mp h
      exact ⟨s,b,e,g,(step p w n s b _ _ e g).mp y⟩
    rintro ⟨s,b,h,g,y⟩
    exact ⟨s,b,(ih s).mpr h,g,(step p w n s b _ _ h g).mpr y⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Ridge
