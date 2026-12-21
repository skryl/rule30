import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystalDigitPin

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Only the last-but-one ray of the finite interval varies when selecting
between AND and OR. The read is therefore majority on two count digits
and the complement of the single fresh raw input.
-/

namespace Field.Crystal.Digit
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r l m w j : Nat} {u v z a b : Trace}

namespace Gate.Pin
open Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane

def pinRay (q : Which) := 354+width q+18

theorem code (q : Which) (a : Bool) (j : Nat) (hj : j<width q+20) :
    (pack q (pin q a)).testBit j =
      if j=width q+18 then a else (pack q (pin q false)).testBit j := by
  rw [pack,pack,Nat.testBit_or,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_shiftLeft]
  by_cases h : width q≤j
  · have u : raw q<2^(width q) := by cases q <;> decide +kernel
    have e := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le u (Nat.pow_le_pow_right (by decide) h))
    have c : ∀b : Which, ∀p : Bool, ∀t : Fin 20,
        (pin b p).testBit t.val = if t.val=18 then p else (pin b false).testBit t.val := by
      intro b; cases b <;> decide +kernel
    have g := c q a ⟨j-width q,by omega⟩
    simp [e,h,g,show j-width q=18 ↔ j=width q+18 by omega]
  simp [h,show j≠width q+18 by omega]

theorem patch (q : Which) (a : Bool) (j : Nat) (hj : j≤pinRay q+1) :
    program q (table a) empty j =
      if j=pinRay q then a else program q (table false) empty j := by
  have r : Field.width Reset.route=354 := rfl
  by_cases k : j<354
  · rw [if_neg (by unfold pinRay;omega)]
    apply Machine.localField (k:=0) Reset.route (by simp) j (by omega)
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt k)
  rw [program,program,Reset.setup,Reset.setup]
  have h (s : Tape) : prefixTape Reset.route s (354+d)=s d := by
    have b := congrFun (Machine.Finite.later Reset.route s) d
    rw [r] at b
    exact b
  have dd : d<width q+20 := by unfold pinRay at hj;omega
  rw [h,h,actual _ _ _ _ dd,actual _ _ _ _ dd,code _ _ _ dd]
  simp [pinRay,Nat.add_assoc]

theorem together (s t : Tape) (i : Nat) : ∀j<16+56*i,
    Machine.Fixed.load i false s j=Machine.Fixed.load i false t j := by
  apply Machine.Fixed.tickSame
  apply Machine.localJoin
  have aux (a b : Tape) : ∀j<56*i,Machine.Fixed.preload i a j=Machine.Fixed.preload i b j := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Machine.Fixed.preload,Machine.Fixed.preload,
        show 56*(i+1)=Field.width Select.finish+56*i by rw [show Field.width Select.finish=56 by rfl]; omega]
      exact Machine.localField _ ih
  exact aux _ _

def input (q : Which) (i : Nat) := 16+56*i+pinRay q

theorem wire (q : Which) (i : Nat) (a : Bool) (j : Nat) :
    clip q (table a) i j =
      if j=input q i then a else clip q (table false) i j := by
  have v : endRay q i=input q i+1 := by unfold endRay input pinRay location;omega
  rw [clip,clip,Rec.concat,Rec.concat]
  by_cases k : j<16+56*i
  · have hj : j<endRay q i+1 := by unfold input at v;omega
    rw [if_pos hj,if_neg (by unfold input;omega),if_pos hj]
    exact together _ _ i j k
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt k)
  rw [v]
  by_cases l : d≤pinRay q+1
  · have hj : 16+56*i+d<input q i+1+1 := by unfold input;omega
    rw [if_pos hj,if_pos hj]
    have e (b : Bool) : init q (table b) i (16+56*i+d)=program q (table b) empty d :=
      congrFun (Machine.Fixed.launch i false (program q (table b) empty)).2 d
    rw [e,e,patch _ _ _ l]
    simp [input]
  simp [input,show ¬16+56*i+d<16+56*i+pinRay q+1+1 by omega,
    show d≠pinRay q by omega]

def majority (p b a : Bool) : Bool := (p && b) || (p && a) || (b && a)

def board (q : Which) (i : Nat) (a : Bool) : Row := fun z =>
  if z= -↑(input q i) then a else row q (table false) i z

theorem one (q : Which) (i : Nat) (a : Bool) :
    board q i a=row q (table a) i := by
  funext z
  rw [board,row,row,RingScan.row,RingScan.row]
  by_cases h : 0<z
  · simp [h,show z≠ -↑(input q i) by omega]
  rw [if_neg (show ¬(z>0) from h),if_neg (show ¬(z>0) from h),wire q i a]
  simp [show (-z).toNat=input q i ↔ z= -↑(input q i) by omega]

theorem vote (q : Which) (i : Nat) (a : Bool) :
    Rule30.run (board q i a) (duration q i) (↑(duration q i)-↑(endRay q i))=
      majority (odd (i/4)) (bit q i) (!a) := by
  rw [one,physical,answer]
  generalize odd (i/4)=p
  generalize bit q i=b
  cases p <;> cases b <;> cases a <;> rfl

end Gate.Pin

end Field.Crystal.Digit

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
