import Rule30.BobbinLogicTailPrimeCheck
import Rule30.GridRevisitVisitQuadPulseBeatMeetView

/-!
A dormant 29-tick input supports two raw 715-site operand fields.
Both return after 29 ticks and shift the dormant phase by five.
The western suffix is free. A changed four-trit input will have a
different transit time depending on the stored operand.
-/
namespace Rule30.LampStop.Carrier29
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

def pulse := digits "2121"

def clock (t : Nat) : Carry := ((digits "00012120202121212121212201220")[t%29]?).getD cold

def start (b : Bool) : Nat :=
  if b then 0x239b1f89f47363f13e8e6c7e27d1cd8fc4fa39b1f89f9e0249bcd1e4f0979a3c9e12f34793c25e68f2784bcd1e4ee4d3fb70c85d369ed90ba6d3db2174da7b642e9b4f6c85d373385a4a206f65a21cf8b6bc03238bc084ea2c8
  else 0x239b1f89f47363f13e8e6c7e27d1cd8fc4fa39b1f89f9e0249bcd1e4f0979a3c9e12f34793b934fedc32174da7b642e9b4f6c85d373385a4a206f65a2d28decb45a51bd968873e2daf00c8e2f16c191c5e2d83238bc084ea2c8

def charge (b : Bool) := 488+29*b.toNat
def width := 715

def rawTick (q : Carry) (x : Nat) : Nat :=
  (x ^^^ ((x <<< 1) ||| (x <<< 2) ||| (if q=hot then 3 else if q=warm then 1 else 0))) % 2^715

def phase (b : Bool) : Nat → Nat
  | 0 => start b
  | t+1 => rawTick (clock t) (phase b t)

def word (b : Bool) (t : Nat) := phase b (t%29)

def waiting (b : Bool) : Trace := (List.range (charge b)).map fun k => clock (5+k)
def report (b : Bool) := waiting b ++ pulse

def Slot (x : Row) (n : Nat) (b : Bool) (p : Nat) :=
  ∀i : Nat, i<715 → x (-↑(n+i:Nat))=(word b p).testBit i

def Packed (x : Row) (n : Nat) (p : Nat) : List Bool → Prop
  | [] => True
  | b::bs => Slot x n b p ∧ Packed x (n+715) (p+5) bs

theorem clock_mod (t : Nat) : clock (t%29)=clock t := by
  unfold clock
  rw [Nat.mod_mod]

theorem clock_congr {t u : Nat} (h : t%29=u%29) : clock t=clock u := by
  unfold clock
  rw [h]

theorem tick_word (b : Bool) (t : Nat) :
    word b (t+1)=rawTick (clock t) (word b t) := by
  have z : phase b 29=start b := by cases b <;> decide +kernel
  unfold word
  rw [←clock_mod t,←phase]
  by_cases l : t%29=28
  · rw [l,show (t+1)%29=0 by omega,z,phase]
  rw [show (t+1)%29=t%29+1 by omega]

theorem output_word (b : Bool) (t : Nat) :
    triple ((word b t).testBit 713) ((word b t).testBit 714)=clock (t+5) := by
  have h : ∀i : Fin 29,
      triple ((phase b i.val).testBit 713) ((phase b i.val).testBit 714)=clock (i.val+5) := by
    cases b <;> decide +kernel
  exact (h ⟨t%29,by omega⟩).trans (clock_congr (by dsimp; omega))

end Rule30.LampStop.Carrier29
