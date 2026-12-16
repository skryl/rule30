import Rule30.CouplerCorridorCatch

/-! The data pin is the eighth cell of the retained eastern ray.
A zero launches a catch. A one produces a permanent shield. -/
namespace Rule30.Coupler.Corridor.Terminal
open Rotor.Front.Pair.Compass
open Queue
open Queue.Flare
open Queue.Flare.Resend.Rise
open Center (word_bit driven)
open Center.Reverse (word crop short)
open Center.Masks (word_next)
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
set_option Elab.async false

variable {x : Row} {a : Int} {m t n : Nat} {b : Bool}

variable {D : Nat}

def suffix (b : Bool) := 6+128*b.toNat
def landing (D : Nat) := 22*D+4
def pin (D : Nat) := edge D+24

theorem atSite (D : Nat) : site (landing D)=edge D-3 := by
  unfold site landing edge
  omega

theorem append (y : Row) (i : Int) (n m : Nat) :
    word y i (n+m)=word y i n+2^n*word y (i+↑n) m := by
  have u := Nat.mod_add_div (word y i (n+m)) (2^n)
  rw [slice,Port.shrink _ _ _ _ (by omega)] at u
  exact u.symm

theorem receive (z : Key.Profile x (edge D) 2)
    (w : word x (edge D+17) 12=suffix b) :
    Ready x (site (landing D)) b := by
  let r := edge D
  have p : Base x r 37 := z.1
  rw [atSite]
  constructor
  · intro i l
    rw [p _ (by unfold r;omega)]
    exact Flare.same (by unfold r;omega)
  have g : word x (r-3) 3=start := by
    rw [word,p _ (by omega),word,p _ (by omega),word,p _ (by omega),word,
      show 37+(r-3-r)=(34:Int) by omega,show 37+(r-3+1-r)=(35:Int) by omega,
      show 37+(r-3+1+1-r)=(36:Int) by omega]
    unfold start
    omega
  change word x (r-3) (3+(17+12))=_
  rw [append _ _ 3,g,show r-3+↑(3:Nat)=r by omega,append _ _ 17,
    show word x r 17=Key.label 2 from z.2,show r+↑(17:Nat)=edge D+17 from rfl,w]
  rfl

theorem Ready.result (h : Ready x (site n) b) : rings x ↔ b=false := by
  cases b
  · exact iff_of_true (caught h).rings rfl
  exact iff_of_false (noSignal h) (by decide)

theorem Ready.bit (h : Ready x a b) : x (a+27)=b := by
  have g := word_bit x a (by decide : 27<32)
  rw [h.2] at g
  change x (a+↑(27:Nat))=b
  rw [←g]
  cases b <;> decide +kernel

theorem Ready.toggle (h : Ready x a b) : Ready (Copy.flip x (a+27)) a (!b) := by
  constructor
  · intro i hi
    rw [Copy.flip,if_neg (by omega),h.1 _ hi]
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases g : i<32
  · have f (b : Bool) (i : Nat) : (input (!b)).testBit i=
        ((input b).testBit i ^^ decide (i=27)) := by
      have w : input (!b)=input b ^^^ 2^27 := by cases b <;> decide +kernel
      rw [w,Nat.testBit_xor,Nat.testBit_two_pow]
      simp only [eq_comm (a:=27)]
    rw [f,←h.2,word_bit _ _ g,word_bit _ _ g,Copy.flip]
    split
    · rw [decide_eq_true (by omega),Bool.xor_true]
    rw [decide_eq_false (by omega),Bool.xor_false]
  have d : input (!b)<2^32 := by cases b <;> decide +kernel
  have r := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt g)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) r),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le d r)]

def Offered (x : Row) (D : Nat) (b : Bool) :=
  word (run x (length D)) (edge D+17) 12=suffix b

theorem Offered.received (h : Offered x D b) :
    Ready (run (grow x D) (length D)) (site (landing D)) b := by
  apply receive (target ..)
  rw [←show word (run x (length D)) (edge D+17) 12=suffix b from h]
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases g : i<12
  · rw [word_bit _ _ g,word_bit _ _ g,keeps _ _ _ _ (by unfold splice;omega)]
  have r := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt g)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) r),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) r)]

theorem Offered.read (h : Offered x D b) :
    run (grow x D) (length D) (pin D)=b := by
  rw [show pin D=site (landing D)+27 by rw [atSite,pin];omega]
  exact h.received.bit

end Rule30.Coupler.Corridor.Terminal
