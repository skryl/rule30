import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystalDialWind

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Three independent bare cells in a common periodic row. A computed
selector on ray v gates the contribution of a second input at v+1 to
an independent target at v+2. No initial cell contains a product.
-/

namespace Field.Crystal.Dial
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r l m w j : Nat} {u v z a b : Trace}

namespace Third

def suffix (b c : Bool) : Tape := fun j => if j=0 then b else if j=1 then c else false

def load (p : Source) (k : Nat) (a b c : Bool) :=
  Wire.load p k a false (suffix b c)

def output (p : Source) (k : Nat) := pin p (k+1)+2

theorem form (p : Source) (k : Nat) (a b c : Bool) (j : Nat) :
    load p k a b c j=if j=Wire.pos p k then a else if j=pin p (k+1)+1 then b
      else if j=output p k then c else load p k false false false j := by
  have h := Wire.bounds p k
  by_cases l : j≤pin p (k+1)
  · have e : load p k a b c j=Wire.load p k a false (suffix false false) j := by
      rw [load,Wire.load,Wire.load]
      by_cases m : j<pin p (k+1)
      · simp [Rec.concat,m]
      simp [Rec.concat,show j=pin p (k+1) by omega]
    rw [e,Wire.layout,if_neg (by unfold output;omega : ¬j=output p k),if_neg (by omega : ¬j=pin p (k+1)+1)]
    by_cases d : j=pin p (k+1)
    · simp [load,Wire.load,Rec.concat,d]
    rw [if_neg d]
    rfl
  simp [load,Wire.load,suffix,Rec.concat,output,show ¬j<pin p (k+1) by omega,
    show ¬j-pin p (k+1)<1 by omega,show j≠Wire.pos p k by omega,
    show j-pin p (k+1)-1=0 ↔ j=pin p (k+1)+1 by omega,
    show j-pin p (k+1)-1=1 ↔ j=pin p (k+1)+2 by omega]

theorem outside (p : Source) (k : Nat) (a b c : Bool) (j : Nat) (h : output p k<j) :
    load p k a b c j=false := by
  unfold output at h
  simp [load,Wire.load,Rec.concat,suffix,show ¬j<pin p (k+1) by omega,
    show ¬j-pin p (k+1)<1 by omega,show j-pin p (k+1)-1≠0 by omega,show j-pin p (k+1)-1≠1 by omega]

def flow (p : Source) (k : Nat) (a b c : Bool) :=
  applyAt p (2^k) (load p k a b c)

def selector (p : Source) (k : Nat) (a : Bool) := a ^^ Wire.polarity p k
def operand (p : Source) (k : Nat) (a : Bool) := flow p k a false false (pin p (k+1)+1)
def sourceBit (p : Source) (k : Nat) (a b : Bool) := flow p k a b false (output p k)

theorem first (p : Source) (k : Nat) (a b c : Bool) :
    flow p k a b c (pin p (k+1))=selector p k a := by
  rw [flow,load,Wire.transfer,Bool.false_xor]
  rfl

theorem second (p : Source) (k : Nat) (a b c : Bool) :
    flow p k a b c (pin p (k+1)+1)=(operand p k a ^^ b) := by
  have h : ∀j<pin p (k+1)+1,load p k a b c j=load p k a false false j := by
    intro j hj
    rw [form p k a b c,form p k a false false]
    simp [output,show j≠pin p (k+1)+1 by omega,show j≠pin p (k+1)+2 by omega]
  have u (d e : Bool) : load p k a d e (pin p (k+1)+1)=d := by
    exact (form p k a d e _).trans (by have := Wire.bounds p k;simp [show pin p (k+1)+1≠Wire.pos p k by omega])
  have t := Machine.Fixed.delta (route p (2^k)) h
  rw [u b c,u false false] at t
  exact (by decide : ∀x y b : Bool,(x ^^ y)=(b ^^ false) → x=(y ^^ b)) _ _ _ t

theorem third (p : Source) (k : Nat) (a b c : Bool) :
    flow p k a b c (output p k)=(sourceBit p k a b ^^ c) := by
  have h : ∀j<output p k,load p k a b c j=load p k a b false j := by
    intro j hj
    rw [form p k a b c,form p k a b false]
    simp [show j≠output p k by omega]
  have u (d : Bool) : load p k a b d (output p k)=d := by
    exact (form p k a b d _).trans (by have := Wire.bounds p k;unfold output;simp [show pin p (k+1)+2≠Wire.pos p k by omega])
  have t := Machine.Fixed.delta (route p (2^k)) h
  rw [u c,u false] at t
  exact (by decide : ∀x y b : Bool,(x ^^ y)=(b ^^ false) → x=(y ^^ b)) _ _ _ t

end Third

end Field.Crystal.Dial

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
