import Rule30.QueueDialRidgeTrip

/-! A pop turns at the existing Ripple mark. An append turns at the
first position with empty history. These tests are local to a single
filter. Even an append to an empty tail uses the same return path. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Ridge
open Pulse (Word)
open Gong (release)
open Ripple (layer network history wait)
local notation "root" => Beacon.code.row []
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 650000

def virgin (x : Row) (s q : Nat) :=
  unused x s q ∧ ∀r<q,¬unused x s r

theorem found (s q : Nat) (p : 0<s) (a : 2^q<2*s) (b : s≤2^q) (r : Nat) :
    virgin root s r ↔ r=q := by
  have f : virgin root s q := by
    refine ⟨(detectable s q p).mpr b,?_⟩
    intro j l h
    have y := (detectable s j p).mp h
    have g : 2^(j+1)≤2^q := Nat.pow_le_pow_right (by decide) l
    rw [Nat.pow_succ] at g;omega
  constructor
  · rintro ⟨e,h⟩
    rcases Nat.lt_trichotomy r q with l|l|l
    · exact False.elim (f.2 _ l e)
    · exact l
    exact False.elim (h _ l f.1)
  rintro rfl;exact f

theorem reach (s q : Nat) (p : 0<s) (g : virgin root s q ∨ Ripple.search root s q) :
    2^q<2*s := by
  rcases g with ⟨_,f⟩|⟨h,_⟩
  · cases q with
    | zero => simp;omega
    | succ q =>
      have h := f q (by omega)
      rw [detectable s q p] at h
      rw [Nat.pow_succ];omega
  obtain ⟨a,e,h⟩ := (Ripple.criterion ..).mp h
  have := Nat.le_mul_of_pos_right (2^q) (show 0<a by omega)
  omega

def pop (x : Row) (s : Nat) (b : Bool) (t : Nat) :=
  ∃q,Ripple.search x s q ∧ trip x s q (if b then 0 else 8) t

def extra (z : Orbit.PairBits) (b : Bool) :=
  if Orbit.answer z=none then b.toNat else 2+2*b.toNat

def push (x : Row) (s : Nat) (b : Bool) (t : Nat) :=
  ∃q,virgin x s q ∧ trip x s q (extra (Orbit.packet x s) b) t

theorem entry (n : Nat) (w : Word) : 0<release (3*n) w :=
  Nat.mul_pos (Nat.two_pow_pos _) (by omega)

theorem popped (n : Nat) (b : Bool) (v : Word) (t : Nat) :
    pop root (release (3*n) (b::v)) b t ↔ t=release (3*(n+1)) v := by
  rw [pop]
  simp only [Ripple.picked _ _ (Ripple.selected n b v),timed _ _ _ _ (entry n _)]
  rw [Nat.mul_succ 3 n,←Gauge.gap (3*n) b v]
  cases b <;> simp [Ripple.station,Nat.pow_add] <;> omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Ridge
