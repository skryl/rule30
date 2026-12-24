import Rule30.QueueDialSieveHead

/-! The turn site chooses the wait from its own phase and the
tag type. The command receiver needs neither the old packet pair
nor the fresh-record channel. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Sieve
open Pulse (Word)
open Gong (release)
open Ripple (layer network wait label Stream Light)
local notation "root" => Beacon.code.row []
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 650000

def pop (f : Stream) (s : Nat) (b : Bool) (t : Nat) :=
  ∃q,find f s q ∧ answer f s q=some b ∧ trip f s q (if b then 0 else 8) t

def extra (q : Nat) (b : Bool) :=
  if q%3=1 then b.toNat else 2+2*b.toNat

def push (f : Stream) (s : Nat) (b : Bool) (t : Nat) :=
  ∃q,virgin f s q ∧ trip f s q (extra q b) t

theorem popAt (n : Nat) (v : Word) (b : Bool) (t : Nat) :
    pop feed (release (3*n) v) b t ↔
      v.head?=some b ∧ Ridge.pop root (release (3*n) v) b t := by
  have p := Ridge.entry n v
  constructor
  · rintro ⟨q,h,g,y⟩
    have e := (picked n v q).mp h
    rw [e,decoded] at g
    exact ⟨g,q,(search ..).mp h,(sameTrip _ _ _ _ p).mp y⟩
  rintro ⟨g,q,h,y⟩
  have f := (search ..).mpr h
  exact ⟨q,f,by rw [(picked n v q).mp f,decoded,g],(sameTrip _ _ _ _ p).mpr y⟩

theorem locally (n : Nat) (v : Word) (q : Nat)
    (h : Ridge.virgin root (release (3*n) v) q) (b : Bool) :
    extra q b=Ridge.extra (Orbit.packet root (release (3*n) v)) b := by
  rw [Ridge.extra,Orbit.decode]
  have p := Ridge.entry n v
  cases v with
  | nil =>
    have e : 2^(3*n+1)=release (3*n) [] := by rw [Nat.pow_succ];rfl
    have f := (Ridge.found _ (3*n+1) p (by rw [e];omega) (Nat.le_of_eq e.symm) q).mp h
    rw [extra,if_pos (by omega),if_pos (by rfl)]
  | cons c v =>
    obtain ⟨a,e⟩ := Orbit.liveBounds (3*n) c v
    have f := (Ridge.found _ _ p a e q).mp h
    rw [extra,if_neg (by omega),if_neg (by simp)]

theorem pushed (n : Nat) (v : Word) (b : Bool) (t : Nat) :
    push feed (release (3*n) v) b t ↔ t=release (3*n) (v++[b]) := by
  have p := Ridge.entry n v
  rw [←Ridge.pushed,push,Ridge.push]
  apply exists_congr
  intro q
  rw [reached _ q p]
  exact and_congr_right fun g => by rw [locally _ _ _ g b,sameTrip _ _ _ _ p]

def write (f : Stream) : Word → Nat → Nat → Prop
  | [],s,t => t=s
  | b::w,s,t => ∃u,push f s b u ∧ write f w u t

theorem written (n : Nat) (v w : Word) (t : Nat) :
    write feed w (release (3*n) v) t ↔ t=release (3*n) (v++w) := by
  induction w generalizing v with
  | nil => simp [write]
  | cons b w ih =>
    rw [write]
    simp only [pushed]
    constructor
    · rintro ⟨u,rfl,h⟩
      simpa using (ih (v++[b])).mp h
    intro h
    exact ⟨_,rfl,(ih _).mpr (by simpa using h)⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Sieve
