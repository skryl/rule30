import Rule30.QueueDialRidgeSearch

/-! Use the next unused station for each appendant bit. No location,
counter, width or timing pulse survives the end of the trip as a
parameter of the following append. The passive histories persist. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Ridge
open Pulse (Word)
open Gong (release)
open Ripple (layer network history wait)
local notation "root" => Beacon.code.row []
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 650000

theorem acquired (s q : Nat) (p : 0<s) (a : 2^q<2*s) (e : s≤2^q)
    (b : Bool) (t : Nat) :
    push root s b t ↔ t=s+2^q*(extra (Orbit.packet root s) b+2) := by
  rw [push]
  constructor
  · rintro ⟨r,h,g⟩
    have y := (found s q p a e r).mp h
    subst r;exact (timed s _ _ _ p).mp g
  exact fun h => ⟨q,(found s q p a e _).mpr rfl,(timed s q _ _ p).mpr h⟩

theorem pushed (n : Nat) (v : Word) (b : Bool) (t : Nat) :
    push root (release (3*n) v) b t ↔ t=release (3*n) (v++[b]) := by
  rw [Orbit.added]
  have p := entry n v
  cases v with
  | nil =>
    have f : 2^(3*n+1)=release (3*n) [] := by rw [Nat.pow_succ];rfl
    rw [acquired _ (3*n+1) p (by rw [f];omega) (Nat.le_of_eq f.symm),
      extra,Orbit.decode,if_pos (by rfl),Nat.pow_succ]
    cases b <;> simp [Pin.span] <;> omega
  | cons c v =>
    obtain ⟨a,e⟩ := Orbit.liveBounds (3*n) c v
    rw [acquired _ _ p a e,extra,Orbit.decode,if_neg (by simp),Pin.span]
    cases b <;> simp

def write (x : Row) : Word → Nat → Nat → Prop
  | [],s,t => t=s
  | b::w,s,t => ∃u,push x s b u ∧ write x w u t

theorem written (n : Nat) (v w : Word) (t : Nat) :
    write root w (release (3*n) v) t ↔ t=release (3*n) (v++w) := by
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

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Ridge
