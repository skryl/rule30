import Rule30.MovingReelNinePulse

/-!
A 66-tick sender. An untouched medium and all legal returning
markers both accept this drive. The medium is marked on return.
-/
namespace Rule30.MovingReel.Nine
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race
open Center.Reverse (word short)
open Center.Masks (pre pre_step)
open Gauge (Shield)

def west := 0x3fffffffeec7da7b4
def east := 0x1316b2d6

def allowed : Nat → Nat
  | 0 => Cancel.limit 6
  | k+1 =>
    let a := west.testBit (66-(k+1))
    let b := east.testBit (66-(k+1))
    Sieve.demand a b &&& pre 9 a (allowed k)

def front : Nat → Nat
  | 0 => word Cancel.Feedback.wall 6 75
  | t+1 => Center.driven (front t) (west.testBit t) % 2^(75-(t+1))

def Guard (z : Row) (t : Nat) :=
  word z 6 (75-t)=front t ∨ (allowed (66-t)).testBit (word z 6 9)=true

set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

private theorem held : Cancel.limit 6 &&& allowed 66=Cancel.limit 6 := by
  decide +kernel

private theorem legal (t : Fin 66) :
    west.testBit t.val=true ∨ (front t.val).testBit 0=east.testBit t.val := by
  decide +revert +kernel

private theorem valid (a b : Bool) (v : Fin 512) :
    (Sieve.demand a b).testBit v.val=true → a=true ∨ v.val.testBit 0=b := by
  decide +revert +kernel

variable {z : Row} {t : Nat}

theorem Guard.finish (a : Guard z 66) : Shield z := by
  rcases a with h|h
  · rw [Shield,Cancel.Feedback.Cascade.Stamp,show 314%11=6 by decide,
      show 9=75-66 by decide,h]
    decide +kernel
  exact h

theorem beginGuard (a : Horn.Pure z ∨ Shield z) : Guard z 0 := by
  rcases a with h|h
  · left
    rw [front]
    apply Center.words_equal
    intro i _
    rw [h _ (by omega),Gauge.base,periodic,Cancel.Feedback.wall]
    exact Rotor.Front.Pair.Compass.Queue.Flare.same (by omega)
  right
  change (Cancel.limit 6).testBit (word z 6 9)=true at h
  change (allowed 66).testBit (word z 6 9)=true
  exact Cancel.Feedback.andRight (v:=word z 6 9) held h

theorem Guard.next (a : Guard z t) (l : t<66) (f : z 5=west.testBit t) :
    (west.testBit t=true ∨ z 6=east.testBit t) ∧ Guard (step z) (t+1) := by
  rcases a with h|h
  · have q := legal ⟨t,l⟩
    dsimp only at q
    rw [←h,Center.word_bit z 6 (by omega),Int.natCast_zero,Int.add_zero] at q
    refine ⟨q,.inl ?_⟩
    rw [show (6:Int)=5+1 by decide,Center.Masks.word_next,
      show 75-(t+1)+1=75-t by omega,show (5:Int)+1=6 by decide,h,f,front]
  rw [show 66-t=66-(t+1)+1 by omega,allowed,
    show 66-(66-(t+1)+1)=t by omega,Nat.testBit_and,Bool.and_eq_true] at h
  have g := valid _ _ ⟨_,short z 6 9⟩ h.1
  dsimp only at g
  rw [Center.word_bit z 6 (by decide),Int.natCast_zero,Int.add_zero] at g
  refine ⟨g,.inr (pre_step z 5 9 _ ?_)⟩
  rw [f];exact h.2

end Rule30.MovingReel.Nine
