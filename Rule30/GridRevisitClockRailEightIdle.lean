import Rule30.GridRevisitClockRailEight
import Rule30.GridRevisitClockRailVerticalAlarm

/-!
The vertical word never occurs in the idle clock at any phase.
Every seven-bit word does occur, so no contiguous shorter word
can distinguish a launch from an indefinitely running clock.
-/
namespace Rule30.Grid.Revisit.ClockRail.Eight
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Race Growth
open Shadow.Control
open Counter (Window)
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 7000

variable {p s n d i k t r q : Nat} {y : Row} {b : Bool}
open Vertical (wave)
open Plan.Packed (ones ones_bit)
set_option exponentiation.threshold 40000

def differences : Nat → Nat
  | 0 => 0
  | i+1 => differences i ||| ((Vertical.triple >>> i) ^^^ (if word i then ones 10695 else 0))

theorem cover : (differences 8 &&& ones 10695)=ones 10695 := by decide +kernel

theorem absent (t : Nat) : ¬∀u<8,wave (t+u)=word u := by
  intro h
  have g : t%10695<10695 := by omega
  have z (m : Nat) (a : m≤8) : (differences m).testBit (t%10695)=false := by
    induction m with
    | zero => simp [differences]
    | succ m ih =>
      have e : wave (t%10695+m)=wave (t+m) := by
        rw [Vertical.raw,Vertical.raw,show (t%10695+m)%10695=(t+m)%10695 by omega]
      rw [differences,Nat.testBit_or,ih (by omega),Bool.false_or,Nat.testBit_xor,
        Nat.testBit_shiftRight,Nat.add_comm m _,Vertical.rotated _ (by omega),e,h _ (by omega)]
      cases word m <;> simp [g]
  have u := congrArg (fun w : Nat => w.testBit (t%10695)) cover
  dsimp only at u
  rw [Nat.testBit_and,z 8 (by decide),ones_bit,decide_eq_true g] at u
  contradiction

theorem silent (j : Int) : ¬rings blank j := by
  rintro ⟨t,h⟩
  apply absent (Vertical.offset j+t)
  intro u l;rw [Nat.add_assoc,←Vertical.column]
  exact h u l

def phaseAt (p r : Nat) := Vertical.offset (↑p+227+↑r)+p

theorem nominal (p r t : Nat) : Pair.nominal p r t=wave (phaseAt p r+t) := by
  rw [phaseAt,Nat.add_assoc,←Vertical.column,blank_run,Pair.nominal,
    show (↑(p+t:Nat)-(↑p+227+↑r):Int)= -227-↑r+↑t by omega]

theorem noEarly (h : ∀u<8,Rule30.run y (t+u) (-6)=Pair.nominal p r (t+u)) :
    ¬hit y (-6) t := by
  intro e
  apply absent (phaseAt p r+t)
  intro i a
  rw [Nat.add_assoc,←nominal,←h _ a]
  exact e i a

end Rule30.Grid.Revisit.ClockRail.Eight
