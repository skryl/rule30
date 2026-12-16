import Rule30.PentaBridgeStrip
import Rule30.FlareInverterWest

/-! An initial receiver shared down to the cell. Only a packed
source argument is supplied to its 29 input sites. Both choices of
reference give the very same western hardware. -/
namespace Rule30.Penta.Bridge
open Rotor.Front.Pair.Compass
open Queue.Flare
set_option Elab.async false

def western (reference : Bool) := Inverter.connect (source reference) 7163 (-1638)

theorem move : Inverter.shift 7163 (-1638)=231091 := by decide +kernel
theorem place : Inverter.place 7163=229453 := by decide +kernel

theorem west (j : Int) (l : j<231064) : western false j=western true j := by
  by_cases v : j<Inverter.place 7163-↑(7163:Nat)
  · exact Inverter.common strict v
  rw [western,western,Inverter.right _ _ _ _ (by omega),Inverter.right _ _ _ _ (by omega),
    move,shared _ _ (by omega),shared _ _ (by omega)]

/-- One input port. No reference, time, program, or verdict parameter. -/
def receiver (z : Nat) : Row :=
  fun j => if j<231064 then western false j else z.testBit (j-231064).toNat

def row (b : Bool) := receiver (rawBits b)

theorem installed (b : Bool) : row b=Inverter.connect (source b) 7163 (-1638) := by
  funext j
  rw [row,receiver]
  split
  · next h =>
    cases b
    · rfl
    exact west j h
  next h =>
    rw [Inverter.right _ _ _ _ (by rw [place];omega),move,←inputTop b,
      show (-27:Int)+↑(j-231064).toNat=j-231091 by omega]

theorem independent (j : Int) (l : j<231064 ∨ 231092<j) : row false j=row true j := by
  rw [row,row,receiver,receiver]
  split
  · rfl
  have v (b : Bool) : rawBits b < 2^(j-231064).toNat :=
    Nat.lt_of_lt_of_le (show rawBits b<2^29 by cases b <;> decide +kernel)
      (Nat.pow_le_pow_right (by decide) (by omega))
  rw [Nat.testBit_lt_two_pow (v false),Nat.testBit_lt_two_pow (v true)]

theorem region (b : Bool) (u : Nat) (j : Int) (l : -8801≤j-↑u) :
    run (row b) u (j+231091)=run (source b) u j := by
  rw [installed,←move,Inverter.original _ _ _ _ _ (by omega)]

theorem stream (b : Bool) (u : Nat) (j : Int) (l : -27≤j-↑u) :
    run (row b) u (j+231091)=run (raw b) u j :=
  (region b u j (by omega)).trans (keep b u j l)

end Rule30.Penta.Bridge
