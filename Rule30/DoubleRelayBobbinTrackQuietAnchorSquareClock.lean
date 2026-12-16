import Rule30.DoubleRelayBobbinTrackQuietAnchorSquareRank

/-! One width-only calibration admits many complete four-input
squares. The search never evaluates the tag program. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Square
open HiddenTile.Ivy.Fifo (Word line)
open TrackBeacon (clock)
open Axis
open Four (relay source table)
set_option Elab.async false


def stride := 2^9*4294967295
def power (n : Nat) := 2^(329+112*n)
def base (n : Nat) := 2^(span n+98)
def curve (n i : Nat) : Paint := fun w =>
  clock.row (Axis.initial (neutral w)+base n+1+stride*i) (clock.tap (span n+2))

theorem transfer (w : Word) :
    Axis.initial (neutral (true::w))=Axis.initial (neutral (false::w))+stride := by
  change Axis.initial (block ⟨true,none⟩ ++ neutral w)=
    Axis.initial (block ⟨false,none⟩ ++ neutral w)+stride
  simp [Axis.initial,age,block,head_byte,stride]
  omega

theorem sweep (n : Nat) : Sweep (curve n) := by
  intro i
  funext w
  rw [side,side,curve,curve,transfer,Nat.mul_succ]
  apply congrArg (fun u => clock.row u (clock.tap (span n+2)))
  omega

theorem second (n : Nat) : Second (curve n) (2^56) := by
  intro i w
  have e : Axis.initial (neutral (false::true::w))=
      Axis.initial (neutral (false::false::w))+(0+2^56*stride) :=
    raise ⟨false,none⟩ (transfer w)
  rw [curve,curve,e,Nat.mul_add,Nat.mul_comm stride (2^56)]
  apply congrArg (fun u => clock.row u (clock.tap (span n+2)))
  omega

theorem relation (n : Nat) : stride*power n=2^(span n+2)*4294967295 := by
  rw [stride,power,Nat.mul_right_comm,←Nat.pow_add,span]
  congr 2 <;> omega

theorem anti (n : Nat) : Anti (curve n) (power n) := by
  intro i w
  simp only [curve,Nat.mul_add stride i,←Nat.add_assoc,relation,clock.stride]
  simp

def shift (n : Nat) := phase n (power n) (curve n)
def which (n : Nat) := gate n (curve n (shift n))
def family (n : Nat) :=
  let g := which n
  labels n (curve n (shift n)) g.j g.k g.a g.b
def contact (n : Nat) := base n+1+stride*shift n-surcharge n (which n)
def input (n : Nat) (w : Word) (x y : Bool) := packet (which n) w x y
def codeBit (n : Nat) (x y : Bool) := corner (which n).a (which n).b x y

theorem capacity (n : Nat) :
    shift n≤2*power n ∧ (which n).j≤n ∧ (which n).k≤n ∧
    2^(n+1)≤32*((n+1)*((n+1)*(family n).length)) :=
  choose n (sweep n) (second n) (anti n)
    (show 2^57∣2^(329+112*n) from Nat.pow_dvd_pow _ (by omega))

theorem nodup (n : Nat) : (family n).Nodup := List.Pairwise.filter _ (distinct n)

variable {n : Nat} {w : Word} (l : w∈family n)
include l

theorem label : w.length=n := (four l).1

theorem fitting (x y : Bool) : age 0 (input n w x y)≤base n := by
  have e : (input n w x y).length+2≤span n+98 := by
    rw [input,packet,Weave.length,size,label l,span]
    omega
  have t := Nat.pow_le_pow_right (by decide : 0<2) e
  have h := Station.bound (input n w x y)
  rw [Nat.pow_add] at t
  rw [age,Nat.pow_zero,Nat.one_mul,base]
  omega

theorem common (x y : Bool) :
    age 0 (input n w x y)+contact n=
      Axis.initial (neutral (vector (which n).j (which n).k w x y))+base n+1+stride*shift n := by
  have e := fitting l x y
  rw [input,displaced,label l] at e
  rw [input,displaced,label l,contact]
  omega

theorem odd : contact n%2=1 := by
  have e := common l true true
  rw [Axis.initial,age,age,Nat.pow_zero,Nat.one_mul,Nat.one_mul,base,Nat.pow_succ',
    stride,Nat.mul_assoc] at e
  omega

theorem capture (x y : Bool) :
    ray (board (input n w x y)) (span n+1) (contact n)=codeBit n x y := by
  have e : ray (board (input n w x y)) (span n+1) (contact n)=
      clock.row (age 0 (input n w x y)+contact n) (clock.tap (span n+2)) := by
    rw [clock.add,show clock.P=1 by rfl,Nat.one_mul]
    rfl
  rw [e,common l]
  exact (four l).2 x y

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Square
