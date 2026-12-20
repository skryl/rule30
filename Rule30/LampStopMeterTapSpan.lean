import Rule30.LampStopMeterTapArithmetic

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxHeartbeats 10000000

/-!
The magnitude of the change can grow without bound. A single generated
pixel controls the carry and the charges of every remaining digit in
this family, even arbitrarily late in the run.
-/

namespace Field.Machine.Finite.Beacon.Tap.Arithmetic
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

def propagate : Station.Program := fun _ => ⟨true,false,.up⟩

theorem forward (k i : Nat) (c : Bool) :
    Station.traverse propagate k ⟨c,i⟩=
    ⟨c,i+48*k+(!c).toNat*k⟩ := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [Station.traverse]
    cases c
    · change Station.traverse propagate k ⟨false,i+3+46⟩=_
      rw [ih]
      simp
      omega
    · change Station.traverse propagate k ⟨true,i+3+45⟩=_
      rw [ih]
      simp
      omega

theorem timing (k r : Nat) :
    partialResult propagate k r=⟨true,45+48*r⟩ := by
  induction r generalizing k with
  | zero => rfl
  | succ r ih =>
    rw [partialResult,ih]
    change (⟨true,45+48*r+3+45⟩ : Registers)=_
    congr 1

variable {q : Bits} {m k : Nat}

theorem span (h : Asked q m) (l : k<m) :
    First (Station.board propagate q) (1395+1440*m) true ∧
    Effect (Station.board propagate q) (Station.edge (k+1)) (45+48*(m-(k+1))) true
      (45+48*m+(k+1)) false := by
  constructor
  · have s := Station.report propagate h
    change First _ (due 5 (Station.traverse propagate m ⟨true,45⟩).pulses
      (Station.traverse propagate m ⟨true,45⟩).data-7)
      (Station.traverse propagate m ⟨true,45⟩).data at s
    rw [forward] at s
    simp only [due,Bool.not_true,Bool.toNat_true,Bool.toNat_false,
      Nat.zero_mul,Nat.add_zero] at s
    rwa [show 12+6*5+30*(45+48*m)+10*1-7=1395+1440*m by omega] at s
  · have f := causal propagate h l
    dsimp only at f
    rw [timing,resume] at f
    let i := 45+48*(m-(k+1))+3+46
    change Effect _ _ _ true (Station.traverse propagate k ⟨false,i⟩).pulses
      (Station.traverse propagate k ⟨false,i⟩).data at f
    rw [forward] at f
    simp only [Bool.not_false,Bool.toNat_true,Nat.one_mul] at f
    rwa [show i+48*k+k=45+48*m+(k+1) by unfold i; omega] at f

end Field.Machine.Finite.Beacon.Tap.Arithmetic
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
