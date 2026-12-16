import Rule30.CompassGrowthCounterRacePairTagShiftPayloadWire

/-!
A nonempty message of m+1 bits. The main column starts after
m+1 unshifted source pairs. Its remaining prefix consists of
c pairs. The two payload stations are 22c sites apart.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Payload

def span (m : Nat) := 22*m+3
def room (n m : Nat) := 2*(m+1)≤block n
def count (n m : Nat) := block n-(m+1)
def gap (n m : Nat) := 22*count n m
def phaseIn (m : Nat) := 22*(m+1)
def stopTime (n m : Nat) := close n-phaseIn m
def port (n m : Nat) : Int := 44*↑(block n)+256+↑(span m)
def farPort (n m : Nat) := port n m+↑(gap n m)
def sufficient (n m : Nat) := room n m ∧ 2^span m ∣ gap n m

variable {n m : Nat}

theorem room.counts (a : room n m) :
    count n m+(m+1)=block n ∧ m+1≤count n m ∧
    span m<gap n m ∧ gap n m+span m<stopTime n m := by
  unfold room at a
  unfold stopTime close gap count phaseIn span;omega

theorem initial (a : room n m) : phaseIn m+gap n m=22*block n := by
  unfold room at a
  unfold phaseIn gap count;omega

theorem total (a : room n m) :
    stopTime n m=gap n m+22*block n ∧ phaseIn m+stopTime n m=close n := by
  have := initial a;unfold stopTime close;omega

theorem same_gap (a : room n m) :
    stopTime n m=11*(2*count n m+2*block n) := by
  rw [(total a).1,gap];omega

/-- A closed sufficient scale. Smaller scales work whenever the
actual finite right edge already has the required return. -/
def pad (m : Nat) := (12*m+23)*4096^((span m+11)/12)
def scaleFor (m : Nat) := (pad m+m+3)/13-1

private theorem calibrate (m : Nat) :
    12*m+23≤pad m ∧ (pad m+m+3)%13=0 := by
  have e (j : Nat) : 12*m+23≤(12*m+23)*4096^j ∧
      ((12*m+23)*4096^j+m+3)%13=0 := by
    induction j with
    | zero => rw [Nat.pow_zero,Nat.mul_one];omega
    | succ j ih => rw [Nat.pow_succ,←Nat.mul_assoc];omega
  exact e _

theorem fits (m : Nat) : sufficient (scaleFor m) m := by
  obtain ⟨a,b⟩ := calibrate m
  have p : block (scaleFor m)=pad m+m+1 := by unfold block scaleFor;omega
  constructor
  · rw [room,p];omega
  rw [gap,count,p,show pad m+m+1-(m+1)=pad m by omega,pad]
  have e : 2^span m ∣ 4096^((span m+11)/12) := by
    rw [show (4096:Nat)=2^12 by decide,←Nat.pow_mul]
    exact Nat.pow_dvd_pow _ (by omega)
  exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left_of_dvd e _) _

end Payload

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
