import Rule30.MovingReelBloomCompiler

/-!
Four symbols for a launch indexed by position modulo four, plus
one gap. The nine upper cells form a marker that returns at the end
of every symbol, independently of the remaining eastern half-line.
-/
namespace Rule30.MovingReel.Sieve
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel (limit)
open Center.Reverse (word short)
open Center.Masks (pre pre_step full zeroes full_bit zeroes_bit)

abbrev Slot := Option (Fin 4)
def ticks : Slot → Nat
  | none => 11
  | some _ => 99

def west : Slot → Nat
  | none => 0x7b4
  | some ⟨0,_⟩ => 0x7b4f69ff2627ff8ff69fda7b4
  | some ⟨1,_⟩ => 0x7b4f69fff99ffff1feefda7b4
  | some ⟨2,_⟩ => 0x7b4f69ffffcf5bfff28fda7b4
  | some _ => 0x7b4f69fff1fffed3feefda7b4

def east : Slot → Nat
  | none => 0x2d6
  | some ⟨0,_⟩ => 0x2d65ac001990006008416b2d6
  | some ⟨1,_⟩ => 0x2d65ac000440000c00016b2d6
  | some ⟨2,_⟩ => 0x2d65ac00002020000c616b2d6
  | some _ => 0x2d65ac000c00010800016b2d6

def demand (a b : Bool) :=
  if a then full 9 else if b then full 9 ^^^ zeroes 9 0 else zeroes 9 0

def allowed (s : Slot) : Nat → Nat
  | 0 => limit 6
  | k+1 =>
    let i := ticks s-(k+1)
    let a := (west s).testBit i
    let b := (east s).testBit i
    demand a b &&& pre 9 a (allowed s k)

def Guard (z : Row) (s : Slot) (t : Nat) :=
  (allowed s (ticks s-t)).testBit (word z 6 9)=true

set_option maxRecDepth 6000
set_option maxHeartbeats 2400000

private theorem stable (s : Slot) :
    limit 6 &&& allowed s (ticks s)=limit 6 := by
  cases s <;> decide +revert +kernel

private theorem valid (a b : Bool) (v : Fin 512) :
    (demand a b).testBit v.val=true → a=true ∨ v.val.testBit 0=b := by
  decide +revert +kernel

variable {s : Slot} {t : Nat} {z : Row}

theorem initial (s : Slot) (a : Gauge.Shield z) : Guard z s 0 :=
  Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.andRight (stable s) a

theorem Guard.last (a : Guard z s (ticks s)) : Gauge.Shield z := by
  rw [Guard,Nat.sub_self,allowed] at a
  exact a

theorem Guard.next (a : Guard z s t) (l : t<ticks s) (f : z 5=(west s).testBit t) :
    ((west s).testBit t=true ∨ z 6=(east s).testBit t) ∧ Guard (step z) s (t+1) := by
  rw [Guard,show ticks s-t=ticks s-(t+1)+1 by omega,allowed,
    show ticks s-(ticks s-(t+1)+1)=t by omega,Nat.testBit_and,Bool.and_eq_true] at a
  have g := valid _ _ ⟨_,short z 6 9⟩ a.1
  dsimp only at g
  rw [Center.word_bit z 6 (by decide),Int.natCast_zero,Int.add_zero] at g
  refine ⟨g,pre_step z 5 9 _ ?_⟩
  rw [f];exact a.2

end Rule30.MovingReel.Sieve
