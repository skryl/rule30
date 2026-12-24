import Rule30.BobbinLogicTailPrimeEpochSwitchArrival
import Rule30.BobbinLogicTailPrimeEpochSwitchFlight
import Rule30.BobbinLogicTailPrimeEpochSwitchFlightData

/-! All instructions are installed strictly beyond a landing ray.
Both possible choices of the pin share the same code and any chosen
continuation. Neither loading operation changes the earlier write path. -/

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory.Switch.Register.Fixed.Flight
open WriteChain (Wave Landing Commands)

set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
set_option Elab.async false

def supply (a b : Tape) (r s n : Nat) (x y tail : Tape) (c : Bool) : Tape := fun j =>
  if j≤r then choose a b c j else cut (code a r s x y n) (r+2*n+1) tail j

def play (a b : Tape) (r s n : Nat) (x y tail : Tape) : Wave :=
  fun c t => data false (supply a b r s n x y tail c) t

variable {a b x y tail : Tape} {r s pin bound n : Nat} {es : List WriteChain.Event}

theorem sameInput (j : Nat) (l : r<j) :
    supply a b r s n x y tail false j=supply a b r s n x y tail true j := by
  rw [supply,supply,if_neg (by omega),if_neg (by omega)]

theorem free (c : Bool) (j : Nat) :
    supply a b r s n x y tail c (r+2*n+1+j)=tail j := by
  rw [supply,if_neg (by omega),cut_tail]

theorem follows : WriteChain.Follows (play a b r s n x y tail) := fun _ _ _ => advance _ _ _

theorem earlier : WriteChain.Same (wave a b) (play a b r s n x y tail) r := by
  intro c t j hj
  have h : Same (r+1) (choose a b c) (supply a b r s n x y tail c) :=
    fun i hi => (if_pos (by omega)).symm
  exact (retained false _ _ t _).mpr h j (by omega)

theorem loaded (h : Landing (wave a b) pin bound es r s) (l : 1≤r) :
    Landing (play a b r s n x y tail) pin bound es r s := by
  apply h.load l (Fixed.follows _ _) follows earlier
  intro j hj
  change visit false _ 0 _=visit false _ 0 _
  rw [Switch.start,Switch.start,sameInput _ hj]

private theorem reference : Same (r+2*n+1) (supply a b r s n x y tail false)
    (code a r s x y n) := by
  intro j hj
  rw [supply]
  split
  · exact (prefixKept n j (by omega)).symm
  exact if_pos hj

theorem commands (h : Landing (wave a b) pin bound es r s) (l : 1≤r) :
    Commands (play a b r s n x y tail) r s n x y := by
  intro c i hi
  let v := play a b r s n x y tail
  have e (j : Nat) (lo : r+2*i<j) (up : j<r+2*n+1) :
      v c (s+i) j=data false (code a r s x y n) (s+i) j := by
    have k : v false (s+i) j=data false (code a r s x y n) (s+i) j :=
      (retained false _ _ (s+i) _).mpr reference j up
    cases c
    · exact k
    exact ((loaded h l).fresh follows i j lo).symm.trans k
  change v c _ _ = _ ∧ v c _ _ = _
  rw [e _ (by omega) (by omega),e _ (by omega) (by omega)]
  exact prepared n i hi

end Field.Pair.Prime.Epoch.Half.Memory.Switch.Register.Fixed.Flight
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
