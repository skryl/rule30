import Rule30.CompassBellApertureSevenSoundPortPilotPhase
import Rule30.CompassBellApertureSevenSoundPortRivetPinSignal

/-! On any raw header a tap can be aligned to a high at a genuine
one-headed launch and a low the specified power of two strobes earlier.
The phase search uses only a reference clock and two addresses. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Reprise
open HeadContact (Train)
open Compass.Pulse (Word)

def rise (b : Nat → Bool) : Nat → Nat
  | 0 => 0
  | m+1 => if b m then rise b m else m

theorem slope {b : Nat → Bool} (z : b 0=false) (m : Nat) (a : b m=true) :
    rise b m<m ∧ b (rise b m)=false ∧ b (rise b m+1)=true := by
  induction m with
  | zero => simp [z] at a
  | succ m ih =>
    rw [rise]
    cases h : b m
    · exact ⟨Nat.lt_succ_self m,h,a⟩
    exact ⟨Nat.lt_succ_of_lt (ih h).1,(ih h).2⟩

variable (e : Train) (j z : Nat)

def gap := 2^(z+1)
def test (i : Nat) := e.phase (gap z*i) (e.ray (j+1))
def low := gap z*rise (test e j z) (2^(j-z))
def shift := 2^j+low e j z+gap z

theorem reference (h : z≤j) :
    e.phase (low e j z) (e.ray (j+1))=false ∧
    e.phase (low e j z+gap z) (e.ray (j+1))=true := by
  have a : test e j z 0=false := by
    rw [test,Nat.mul_zero,←Nat.mul_zero (2^(j+1)),e.value]
    rfl
  have b : test e j z (2^(j-z))=true := by
    rw [test,gap,←Nat.pow_add,show z+1+(j-z)=j+1 by omega,←Nat.mul_one (2^(j+1)),e.value]
    rfl
  have r := (slope a _ b).2
  unfold test at r
  rw [Nat.mul_succ] at r
  exact r

theorem literal (h : z≤j) (b : Bool) (u : Word) :
    e.phase (shift e j z+Queue.launch j (b::u)) (e.ray (j+1))=b := by
  have g : shift e j z+Queue.launch j (b::u)=
      (low e j z+gap z)+2^(j+1)*(3+b.toNat+4*body u) := by
    rw [shift,formula,body,Nat.pow_succ,Nat.mul_assoc]
    have m : 2^j+2^j*(4+2*b.toNat+8*body u+1)=2^j*(2*(3+b.toNat+4*body u)) := by
      rw [Nat.add_comm,←Nat.mul_succ]
      congr 1
      omega
    omega
  rw [g]
  cases b
  · rw [show 3+false.toNat+4*body u=1+2*(1+2*body u) by simp;omega,
      Nat.mul_add,Nat.mul_one,←Nat.add_assoc,Pilot.cycle,
      Bool.eq_not_of_ne (Pilot.displacement _ _ _).1,(reference e j z h).2]
    rfl
  rw [show 3+true.toNat+4*body u=2*(2+2*body u) by simp;omega,Pilot.cycle]
  exact (reference e j z h).2

theorem previous (h : z≤j) (u : Word) {a : Nat}
    (q : a+gap z=Queue.launch j (true::u)) :
    e.phase (shift e j z+a) (e.ray (j+1))=false := by
  have g : shift e j z+a=low e j z+2^(j+1)*(2*(2+2*body u)) := by
    rw [formula,body] at q
    rw [shift,Nat.pow_succ,Nat.mul_assoc]
    have m : 2^j+2^j*(4+2*true.toNat+8*body u+1)=2^j*(2*(2*(2+2*body u))) := by
      rw [Nat.add_comm,←Nat.mul_succ]
      congr 1
      simp
      omega
    omega
  rw [g,Pilot.cycle]
  exact (reference e j z h).1

end Reprise

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
