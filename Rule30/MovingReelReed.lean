import Rule30.MovingReelNeedleReload

/-!
The two inputs travel down one pin, four ticks apart. The entire
driving trace is fixed except for those two bits. At tick 41 the
eastern cell contains the first bit gated by the second.
-/
namespace Rule30.MovingReel.Reed
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race
open Center.Reverse (word short)
open Center.Masks (pre pre_step)
open Gauge (Shield)

abbrev Slot := Bool × Bool
def result (p : Slot) := p.1 && !p.2

def west (p : Slot) :=
  0x3da7fffeeed3da7b4 ||| (if p.1 then 2^32 else 0) ||| (if p.2 then 2^36 else 0)
def east := 0x210000001096b2d6

def pass (p : Slot) (t : Nat) := if t=41 then false else (west p).testBit t
def expect (p : Slot) (t : Nat) := if t=41 then result p else east.testBit t

def allowed (p : Slot) : Nat → Nat
  | 0 => Cancel.limit 6
  | k+1 =>
    let t := 66-(k+1)
    Sieve.demand (pass p t) (expect p t) &&& pre 9 ((west p).testBit t) (allowed p k)

def Guard (z : Row) (p : Slot) (t : Nat) :=
  (allowed p (66-t)).testBit (word z 6 9)=true

set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

private theorem stable (p : Slot) : Cancel.limit 6 &&& allowed p 66=Cancel.limit 6 := by
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> decide +kernel

private theorem valid (a b : Bool) (v : Fin 512) :
    (Sieve.demand a b).testBit v.val=true → a=true ∨ v.val.testBit 0=b := by
  decide +revert +kernel

variable {z : Row} {p : Slot} {t : Nat}

theorem initial (f : Shield z) (p : Slot) : Guard z p 0 :=
  Cancel.Feedback.andRight (stable p) f

theorem Guard.finish (h : Guard z p 66) : Shield z := h

theorem Guard.next (a : Guard z p t) (l : t<66) (f : z 5=(west p).testBit t) :
    ((west p).testBit t=true ∨ z 6=east.testBit t) ∧
    (t=41 → z 6=result p) ∧ Guard (step z) p (t+1) := by
  rw [Guard,show 66-t=66-(t+1)+1 by omega,allowed,
    show 66-(66-(t+1)+1)=t by omega,Nat.testBit_and,Bool.and_eq_true] at a
  have g := valid _ _ ⟨_,short z 6 9⟩ a.1
  dsimp only at g
  rw [Center.word_bit z 6 (by decide),Int.natCast_zero,Int.add_zero] at g
  refine ⟨?_,?_,pre_step z 5 9 _ ?_⟩
  · by_cases h : t=41
    · subst t;left;rcases p with ⟨b,c⟩;cases b <;> cases c <;> rfl
    simpa [pass,expect,h] using g
  · intro h;simpa [pass,expect,h] using g
  rw [f];exact a.2

end Rule30.MovingReel.Reed
