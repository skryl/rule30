import Rule30.QuickJumpLayout

/-!
The boundary clock consists of an ordinary eight-tick NAND pass
followed by a twelve-tick pass. The left rail for this twenty-tick
cycle joins the same period-155 tail as the ten-tick controller.
-/
namespace Rule30.Quick.Twenty
open Decade (Rail Pair push pull pairs packed)

def clock (t : Nat) := (0x7ff7f:Nat).testBit (t%20)
def turn (w : Nat) := ((w >>> 1) &&& 524287) ||| ((w &&& 1) <<< 19)
def inverse (p : Nat × Nat) := (turn p.1 ^^^ (p.1 ||| p.2), p.1)
def column : Nat → Nat × Nat
  | 0 => (0x7ff7f,0)
  | i+1 => inverse (column i)
def field (t i : Nat) : Pair :=
  ((column i).1.testBit (t%20),(column i).2.testBit (t%20))
def ground (t : Nat) : Rail := fun i => (field t i).1

theorem zero (t : Nat) : ground t 0=clock t := rfl

theorem pulse (t : Nat) : clock t=decide (t%20≠7 ∧ t%20≠19) :=
  (show ∀ i : Fin 20, (0x7ff7f:Nat).testBit i.val=decide (i.val≠7 ∧ i.val≠19)
    by decide) ⟨t%20,by omega⟩

theorem period (t : Nat) : ground (t+20)=ground t := by
  funext i
  rw [ground,ground,field,field,show (t+20)%20=t%20 by omega]

private theorem bit (w t : Nat) :
    (turn w).testBit (t%20)=w.testBit ((t+1)%20) := by
  rw [turn,Nat.testBit_or,Nat.testBit_and]
  rw [show 524287=2^19-1 by decide,Nat.testBit_two_pow_sub_one,
    Nat.testBit_shiftLeft,Nat.testBit_and]
  by_cases h : t%20<19
  · simp [h,show ¬19≤t%20 by omega,show 1+t%20=(t+1)%20 by omega]
  simp [show t%20=19 by omega,show (t+1)%20=0 by omega]

theorem backward (t i : Nat) :
    field t (i+1)=push (ground (t+1) i) (field t i) := by
  simp only [field,column,inverse,Nat.testBit_xor,Nat.testBit_or,bit,
    ground,push,localRule]

theorem restore (t : Nat) : pull (ground (t+1)) (clock t,false)=ground t := by
  have b : field t 0=(clock t,false) := by simp [field,column,clock]
  have m (i : Nat) : pairs (ground (t+1)) (clock t,false) i=field t i := by
    induction i with
    | zero => exact b.symm
    | succ i ih => rw [pairs,backward,ih]
  funext i
  exact congrArg Prod.fst (m i)

private def walk (p : Nat × Nat) : Nat → Nat × Nat
  | 0 => p
  | n+1 => inverse (walk p n)

private theorem block {p q : Nat × Nat} {i : Nat} (h : column i=p) (n : Nat)
    (u : walk p n=q) : column (i+n)=q := by
  rw [←u,←h]
  clear u h
  induction n with
  | zero => rfl
  | succ n ih => rw [walk,←ih];rfl

set_option maxRecDepth 5000 in
private theorem aligned : column 1555=(917375,349525) := by
  have b0 : column 0=(0x7ff7f,0) := rfl
  have b1 : column 128=(514244,348024) := block b0 128 (by decide +kernel)
  have b2 : column 256=(139274,212963) := block b1 128 (by decide +kernel)
  have b3 : column 384=(660751,771594) := block b2 128 (by decide +kernel)
  have b4 : column 512=(403165,277313) := block b3 128 (by decide +kernel)
  have b5 : column 640=(408384,10367) := block b4 128 (by decide +kernel)
  have b6 : column 768=(393723,786089) := block b5 128 (by decide +kernel)
  have b7 : column 896=(61542,925627) := block b6 128 (by decide +kernel)
  have b8 : column 1024=(786693,522745) := block b7 128 (by decide +kernel)
  have b9 : column 1152=(312817,476252) := block b8 128 (by decide +kernel)
  have b10 : column 1280=(222774,900051) := block b9 128 (by decide +kernel)
  have b11 : column 1408=(464573,331924) := block b10 128 (by decide +kernel)
  have b12 : column 1536=(364900,266500) := block b11 128 (by decide +kernel)
  have b13 : column 1555=(917375,349525) := block b12 19 (by decide +kernel)
  exact b13

theorem joined (t i : Nat) : field (t+8) (i+1555)=Decade.field t i := by
  induction i generalizing t with
  | zero =>
    simp only [field,Nat.zero_add,aligned,Decade.field,Decade.column]
    have a : ∀ d : Fin 20,
        ((917375:Nat).testBit ((d.val+8)%20),(349525:Nat).testBit ((d.val+8)%20))=
          ((511:Nat).testBit (d.val%10),(341:Nat).testBit (d.val%10)) := by decide +kernel
    have b := a ⟨t%20,by omega⟩
    simp only [show (t%20+8)%20=(t+8)%20 by omega,show t%20%10=t%10 by omega] at b
    exact b
  | succ i ih =>
    rw [Nat.succ_add,backward,Decade.backward t i,ih,ground,
      show t+8+1=t+1+8 by omega,ih]
    rfl

theorem tail (i : Nat) : ground 8 (i+1555)=Decade.ground 0 i :=
  congrArg Prod.fst (joined 0 i)

end Rule30.Quick.Twenty
