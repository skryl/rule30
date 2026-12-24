import Rule30.QueueDialSieveOpening

/-! A live pop returns the head bit with the inward tag. Only then
does the fixed table issue its appends. Once a query returns an
empty answer no further command can start. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Sieve
open Pulse (Word)
open Gong (release)
open Ripple (layer network wait label Stream Light)
local notation "root" => Beacon.code.row []
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 650000

local notation "flow" => HiddenTile.Ivy.Fifo.line

def path (p : CTS.Program) (f : Stream) (d : Nat) : Nat → Nat → Prop
  | 0,t => start f d t
  | n+1,t =>
    ∃s b,path p f d n s ∧
      ∃u,pop f s b u ∧ write f (production p (3*n) b) u t

theorem step (n : Nat) (v : Word) (b : Bool) (r : Word) (t : Nat) :
    let s := release (3*n) v
    (∃u,pop feed s b u ∧ write feed r u t) ↔
      Orbit.answer (Orbit.packet root s)=some b ∧
        ∃u,Ridge.pop root s b u ∧ Ridge.write root r u t := by
  dsimp only
  rw [Orbit.decode]
  simp only [popAt]
  have join (g : v.head?=some b) (u : Nat) (h : Ridge.pop root (release (3*n) v) b u) :
      write feed r u t ↔ Ridge.write root r u t := by
    cases v with
    | nil => contradiction
    | cons c v =>
      obtain rfl := Option.some.inj g
      rw [Ridge.popped] at h
      rw [h,written,Ridge.written]
  constructor
  · rintro ⟨u,⟨g,h⟩,y⟩
    exact ⟨g,u,h,(join g u h).mp y⟩
  rintro ⟨g,u,h,y⟩
  exact ⟨u,⟨g,h⟩,(join g u h).mpr y⟩

variable (p : CTS.Program) (w : Word)

theorem invariant (n s : Nat) (h : Ridge.path p root (body w) n s) :
    (∀i<n,flow p w i≠[]) ∧ s=release (3*n) (flow p w n) := by
  obtain ⟨a,g⟩ := (Ripple.route p w n s).mp ((Ridge.route p w n s).mp h)
  exact Orbit.sound p w n s a g

theorem route (n t : Nat) : path p feed (body w) n t ↔ Ridge.path p root (body w) n t := by
  induction n generalizing t with
  | zero => exact begins _ _
  | succ n ih =>
    rw [path,Ridge.path]
    simp only [ih]
    apply exists_congr
    intro s
    apply exists_congr
    intro b
    apply and_congr_right
    intro h
    rw [(invariant p w n s h).2]
    exact step n _ b _ t

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Sieve
