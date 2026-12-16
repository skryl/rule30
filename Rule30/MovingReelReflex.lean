import Rule30.MovingReelPulse

/-!
Site 6 reports the result of the first gate. The next two ticks
relay its complement through site 7. A third, independent input
arrives in the meantime. Three ticks after the first result, site
6 reports the second gate.
-/
namespace Rule30.MovingReel.Reflex
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel (limit)
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade (Low)
open Center.Masks (full zeroes)
open Center.Reverse (word short)
open Sieve (Ready)
open Pulse (Plan allowed along send trace)
open Reed (Slot result)

def west (p : Slot) (u : Bool) := 0x1ed3fffffbeeed3da7b4 |||
  (if p.1 then 2^32 else 0) ||| (if p.2 then 2^36 else 0) ||| (if u then 2^42 else 0)
def east := 0x1080000000010821042
def gate (r : Bool) := Sieve.demand false r &&& (full 9 ^^^ zeroes 9 1) &&&
  (if r then full 9 ^^^ zeroes 9 2 else full 9)
def need (p : Slot) (t : Nat) := if t=41 then gate (result p) else full 9

set_option maxRecDepth 7000
set_option maxHeartbeats 3000000

private theorem stable (p : Slot) (u : Bool) :
    limit 6 &&& allowed 77 (west p u) east (need p) 77=limit 6 := by
  rcases p with ⟨b,c⟩
  cases b <;> cases c <;> cases u <;> decide +kernel

def plan (p : Slot) (u : Bool) : Plan := ⟨77,west p u,east,need p,stable p u⟩

private theorem valid (r : Bool) (v : Fin 512) :
    (gate r).testBit v.val=true →
      v.val.testBit 0=r ∧ v.val.testBit 1=true ∧ (r=true → v.val.testBit 2=true) := by
  decide +revert +kernel

def loaded (p : Slot) (u : Bool) (z y : Row) := Ready z (send (plan p u) y)

variable {p q : Slot} {u : Bool} {z x y : Row}

theorem loaded.sent (a : loaded p u z y) : Ready (run z 77) y := Pulse.sent a

theorem loaded.pins (a : loaded p u z y) :
    run z 32 5=p.1 ∧ run z 36 5=p.2 ∧ run z 42 5=u ∧
    run z 41 5=true ∧ run z 43 5=true := by
  rw [trace a (by dsimp only [plan];decide),trace a (by dsimp only [plan];decide),trace a (by dsimp only [plan];decide),
    trace a (by dsimp only [plan];decide),trace a (by dsimp only [plan];decide)]
  rcases p with ⟨b,c⟩
  cases b <;> cases c <;> cases u <;> decide +kernel

theorem loaded.entry (a : loaded p u z y) :
    run z 41 6=result p ∧ run z 41 7=true ∧ (result p=true → run z 41 8=true) := by
  have h := (along a (t:=41) (by dsimp only [plan];decide)).guard.check (by dsimp only [plan];decide)
  have e := valid (result p) ⟨_,short (run z 41) 6 9⟩ h
  dsimp only at e
  rw [Center.word_bit _ _ (by decide),Center.word_bit _ _ (by decide),
    Center.word_bit _ _ (by decide)] at e
  exact e

theorem loaded.common (a : loaded p u z y) (b : loaded q u x y) :
    Low (run z 41) (run x 41) := by
  apply Pulse.common (p:=plan p u) (q:=plan q u) rfl _ rfl (by dsimp only [plan];decide) a b
  intro r h _
  simp only [plan,west,Nat.testBit_or,Sieve.cap,show ¬32=r by omega,show ¬36=r by omega]
  simp

end Rule30.MovingReel.Reflex
