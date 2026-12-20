import Rule30.SelectorImage

/-!
Every physical comparison uses the same 588 sites for both signs.
Only the site at local offset 427 (positive) or 215 (negative)
depends on the operand. That site is always an unnegated bit.
-/
namespace Rule30.Selector
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Field.Write
open TwentyThree.ArrayBit.Parallel.Ripple (history)
set_option maxHeartbeats 20000000
set_option maxRecDepth 15000
set_option Elab.async false
set_option exponentiation.threshold 2048

variable {x y s : Tape} {n i j k : Nat} {b c d : Bool}

def held (d : Bool) := Repeat.manyBits Write.eight (Write.code d)

theorem point (d : Bool) (i : Nat) (l : i<34) :
    (held d).testBit i=(if i=17 then !d else (held false).testBit i) := by
  have e : ∀b : Bool,∀j : Fin 34,(held b).testBit j.val=
      (if j.val=17 then !b else (held false).testBit j.val) := by decide +kernel
  exact e d ⟨i,l⟩

theorem image_load (d : Bool) (s : Tape) (i : Nat) :
    image (Write.load d s) i =
      (if i<34 then (if i=17 then !d else (held false).testBit i)
       else image s (i-34)) := by
  rw [Write.load,pieces (Write.locked d),Rec.concat]
  split
  · exact point _ _ (by assumption)
  rfl

def fixed (w : List Bool) := image (prefixTape w (fun _ => false))

theorem image_prefix (w : List Bool) (s : Tape) (i : Nat) :
    image (prefixTape w s) i =
      (if i<Field.width w then fixed w i else image s (i-Field.width w)) := by
  unfold fixed
  induction w generalizing i with
  | nil => simp [prefixTape,Field.width]
  | cons b w ih =>
    rw [prefixTape,prefixTape,pieces (Field.locked b),pieces (Field.locked b),
        Rec.concat,Rec.concat,Field.width]
    by_cases h : i<extent b
    · rw [if_pos h,if_pos (by omega : i<extent b+Field.width w),if_pos h]
    simp only [if_neg h,ih,show i-extent b<Field.width w ↔ i<extent b+Field.width w by omega,
      Nat.sub_sub]

def fastBase := image (fast false (fun _ => false))

theorem fast_draw (d : Bool) (s : Tape) (i : Nat) :
    image (fast d s) i =
      (if i<178 then if i=17 then !d else fastBase i
       else image s (i-178)) := by
  simp only [fastBase,fast,image_load,image_prefix,fast_size]
  by_cases h : i<34
  · simp only [if_pos h,if_pos (show i<178 by omega)]
    split <;> rfl
  simp only [if_neg h,if_neg (show i≠17 by omega),show i-34<144 ↔ i<178 by omega,
    show i-34-144=i-178 by omega]
  split <;> rfl

def slowBase := image (slow false (fun _ => false))

theorem slow_draw (d : Bool) (s : Tape) (i : Nat) :
    image (slow d s) i =
      (if i<232 then if i=37 then !d else slowBase i
       else image s (i-232)) := by
  have h : Field.width [true]=20 := rfl
  simp only [slowBase,slow,image_prefix,h,image_load,slow_size]
  by_cases l : i<20
  · simp only [if_pos l,if_pos (show i<232 by omega),if_neg (show i≠37 by omega)]
  by_cases m : i-20<34
  · simp only [if_neg l,if_pos m,if_pos (show i<232 by omega),
      show i-20=17 ↔ i=37 by omega]
    split <;> rfl
  simp only [if_neg l,if_neg m,if_neg (show i≠37 by omega),
    show i-20-34<178 ↔ i<232 by omega,show i-20-34-178=i-232 by omega]
  split <;> rfl

def pin (want : Bool) : Nat := if want then 427 else 215

theorem pin_bound (w : Bool) : pin w<588 := by cases w <;> decide

theorem draw (w b : Bool) (s : Tape) (i : Nat) :
    image (cellTest w b s) i =
      (if i<588 then
         if i=pin w then b else image (cellTest w false (fun _ => false)) i
       else image s (i-588)) := by
  simp only [cellTest, fast_draw, slow_draw]
  by_cases e : i<178
  · have h : i≠pin w := by cases w <;> unfold pin <;> simp <;> omega
    simp only [if_pos e,if_pos (show i<588 by omega),if_neg h]
  by_cases u : i-178<232
  · simp only [if_neg e,if_pos u,if_pos (show i<588 by omega),
      show i-178=37 ↔ i=215 by omega]
    cases w <;> simp [pin] <;> split <;> simp_all <;> omega
  by_cases v : i-178-232<178
  · simp only [if_neg e,if_neg u,if_pos v,if_pos (show i<588 by omega),
      show i-178-232=17 ↔ i=427 by omega]
    cases w <;> by_cases r : i=427 <;> simp [pin,r,show i≠215 by omega]
  simp only [if_neg e,if_neg u,if_neg v,if_neg (show ¬i<588 by omega),
    show i-178-232-178=i-588 by omega]

end Rule30.Selector
