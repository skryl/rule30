import Rule30.TwoReachRaceMotionEdit
import Rule30.TwoFiveVelocityRestore
import Rule30.TwoFiveVelocityResidue
import Rule30.DoubleTapeCascadeSwitch

/-!
The immediate and delayed arrivals have different upper profiles.
Their common nineteen-bit gate controls every ray through 185 at
the transfer tick, including both low and signed pairs. A single
comparison gives the whole lower half-line for the carry chain.
-/
namespace Rule30.Two.Reach.Race.Timed
open Feedback.Five.Arrival
open Rotor.Front.Pair.Compass
open DoubleTape
open Direction (Timer)
open Receiver.Socket
open Packet Plan.Packed
open Ruler (frame)

def gateWord := Feedback.Five.Arrival.word false true false
def Fits (x : Row) := Has x 184 19 gateWord

private def core (w : Nat) := join 1 5 w gateWord

private theorem stable (w : Fin 32) :
    Stride.checkSteps (Packet.evolve (core w.val) 12) 7 24 (core w.val)
      [true,true,true,true]=true := by
  decide +revert +kernel

variable {x y : Row}

private theorem after (h : Fits x) (j : Int) (lo : 179≤j) (hi : j<186) :
    frame x 12 j=(Packet.evolve (core (Center.Reverse.word x 179 5)) 12).testBit (j-179).toNat := by
  let w := Center.Reverse.word x 179 5
  have l : w<32 := Center.Reverse.short ..
  have low : Has x 179 5 w := fun _ hi => Center.word_bit _ _ hi
  have b := Stride.sound (low.append h) (stable ⟨w,l⟩)
  have f := b (j-179).toNat (by omega)
  change _=run x 12 (179+↑(12:Nat)+↑(j-179).toNat) at f
  rw [Ruler.frame,show j+↑(12:Nat)=179+↑(12:Nat)+↑(j-179).toNat by omega]
  exact f.symm

theorem equal (a : Fits x) (b : Fits y) (u : ∀ j<184, x j=y j) (j : Int) (hi : j<186) :
    frame x 12 j=frame y 12 j := by
  by_cases lo : j<179
  · apply light_cone
    intro i low top
    by_cases k : i<184
    · exact u i k
    have e := (a (i-184).toNat (by omega)).symm.trans (b _ (by omega))
    rwa [show (184:Int)+↑(i-184).toNat=i by omega] at e
  rw [after a j (by omega) hi,after b j (by omega) hi]
  have w : Center.Reverse.word x 179 5=Center.Reverse.word y 179 5 := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases p : i<5
    · rw [Center.word_bit _ _ p,Center.word_bit _ _ p,u _ (by omega)]
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Center.Reverse.short ..)
      (Nat.pow_le_pow_right (by decide) (by omega))),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Center.Reverse.short ..)
      (Nat.pow_le_pow_right (by decide) (by omega)))]
  rw [w]

def shadow (x : Row) : Row :=
  fun j => if j<184 then inlet x j else Direction.loadCount 0 false true false j

theorem timer (x : Row) : Timer (shadow x) 0 false true false := Timer.load _ _ _ _ _

theorem common (a : Tap x false true false) (r : Record 0 x) (j : Int) (hi : j<186) :
    frame (inlet x) 5922 j=frame (shadow x) 5922 j := by
  have g : Fits (frame (shadow x) 5910) := by
    have t := Transfer.entrance (timer x)
    have d (i : Fin 19) :
        gateWord.testBit i.val=(Direction.gateWord false true false true).testBit i.val := by
      decide +revert +kernel
    exact fun i hi => (d ⟨i,hi⟩).trans (t i (by omega)).symm
  rw [show 5922=5910+12 by decide,Ruler.add,Ruler.add (shadow x)]
  exact equal (a.gate r) g (a.low r) j hi

theorem downstream (a : Tap x false true false) (r : Record 0 x) (j : Int) (hi : j<170) :
    frame (inlet x) 5930 j=frame (shadow x) 5930 j := by
  rw [show 5930=5922+8 by decide,Ruler.add,Ruler.add (shadow x)]
  exact light_cone (fun _ _ top => common a r _ (by omega))

end Rule30.Two.Reach.Race.Timed
