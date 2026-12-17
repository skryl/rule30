import Rule30.TrackPairReadSnapshotTaps

/-! Remove the emitted suffix from the proposed history before
testing the physical word. The reduced precision depends on the
length of the initial queue that could succeed, even if it takes
many more deletions to consume the appended bits. -/
namespace Rule30.TrackPairRead.Snapshot
open Rotor.Front.Pair.Compass
open Queue (Panel panel body)
open Pulse (Word)
open TrackFlag.Walk (valid wins index plan date cycle exponent)
set_option Elab.async false
set_option maxHeartbeats 2300000

def initial (p : CTS.Program) (e : Nat) :=
  let h := plan p e
  h.take (h.length-(written p h).length)

def possible (p : CTS.Program) (e : Nat) := wins p (initial p e) e

def precision (p : CTS.Program) (e : Nat) := 3*(initial p e).length+3

variable {p : CTS.Program} {w : Word} {e : Nat}

theorem expected (p : CTS.Program) (w : Word) (e : Nat) :
    wins p w e ↔ possible p e ∧ initial p e=w := by
  constructor
  · intro h
    let v := written p (plan p e)
    have a : plan p e=w++v := h
    have u : (plan p e).length-v.length=w.length := by rw [a,List.length_append];omega
    have y : initial p e=w := by
      change (plan p e).take ((plan p e).length-v.length)=w
      rw [u,a,List.take_left]
    exact ⟨by rw [possible,y];exact h,y⟩
  rintro ⟨h,rfl⟩
  exact h

theorem reduced (g : valid p e) : precision p e≤exponent e := by
  have a := TrackFlag.Walk.enough g
  have b : (initial p e).length≤(plan p e).length := List.length_take_le' ..
  unfold precision
  omega

theorem shift (g : valid p e) (h : possible p e) (w : Word) :
    index p w e+body (initial p e)=3*cycle e+body w := by
  have v := TrackFlag.Walk.winning g h
  unfold index at *
  omega

theorem target (g : valid p e) (h : possible p e) :
    2^precision p e ∣ index p w e ↔ wins p w e := by
  have d : 2^precision p e ∣ 3*cycle e :=
    Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 2 (reduced g)) _
  refine ⟨?_,fun a => by rw [TrackFlag.Walk.winning g a];exact d⟩
  intro a
  have z := shift g h w
  obtain ⟨r,b⟩ := a
  obtain ⟨s,c⟩ := d
  have m : body (initial p e)<2^precision p e :=
    Nat.lt_of_lt_of_le (Queue.bounded _) (Nat.pow_le_pow_right (by decide) (by unfold precision;omega))
  have l : s≤r := by
    by_cases j : r+1≤s
    · have f := Nat.mul_le_mul_left (2^precision p e) j
      rw [Nat.mul_succ,←b,←c] at f
      omega
    omega
  apply (expected ..).mpr
  refine ⟨h,?_⟩
  have u : height ((initial p e).length+1)=2^precision p e := by
    rw [height,precision,Nat.mul_succ]
  have t := Nat.mul_le_mul_left (2^precision p e) l
  rw [←b,←c] at t
  have y := align (initial p e).length (r-s) w [] (initial p e) (by simp) (by
    rw [body,Nat.mul_zero,Nat.add_zero,u,Nat.mul_sub,←b,←c]
    omega)
  simpa using y

end Rule30.TrackPairRead.Snapshot
