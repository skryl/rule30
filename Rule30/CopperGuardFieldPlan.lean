import Rule30.CopperGuardFieldAge

/-!
Specialization of the arithmetic gate. Calibration sees only
the two input lengths. The lower field encodes the early groups.
All later choices, including the complementary copies, occupy
upper digits and have no effect on the gate's answer.
-/
namespace Rule30.Copper.GuardField
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word line tick)
open ForwardLoom.Bobbin (source X Y copies)
open ForwardLoom.Bobbin.Fifo
open Queue.Flare.Focus.Path (state live)
open Queue.Binary (age body)
open GuardBobbin (Q zeros blocks five)

open GuardScreen (modulus)

def bits (m n : Nat) := 25*mass m n+2
def sizeAt (m n r h : Nat) := 5*h+width r m n+3
def setup (m n : Nat) : GuardScreen.Setup where
  prog := source
  m := 2^bits m n
  lo := bits m n
  bound r := 2^(5*width r m n+2)
  rank r h := J (sizeAt m n r h) m n
  space r h := by unfold J base sizeAt width;omega

def plan (m n : Nat) := GuardScreen.plan (setup m n)
def a (m n : Nat) := (plan m n).a
def b (m n : Nat) := (plan m n).h-a m n
def r (m n : Nat) := (plan m n).r
def N (m n : Nat) := sizeAt m n (r m n) (plan m n).h
def R (m n : Nat) := J (N m n) m n
def E (m n : Nat) := GuardBobbin.origin (N m n)
def code (x y : Word) :=
  input (a x.length y.length) (b x.length y.length) (r x.length y.length) x y
def increment (x y : Word) := inc (inner (r x.length y.length) x y)

theorem sizes (m n : Nat) : span (a m n) (b m n) (r m n) m n=N m n := by
  have g : a m n<(plan m n).h := (GuardScreen.shape (setup m n)).2.1
  unfold b span N sizeAt
  omega

theorem gap (m n : Nat) : bits m n≤r m n := (GuardScreen.shape (setup m n)).1

variable (x y : Word)

theorem pin :
    age 0 (code x y)=E x.length y.length+Q^a x.length y.length*increment x y := by
  rw [code,changed,sizes];rfl

theorem allowed :
    increment x y≤(setup x.length y.length).bound (r x.length y.length) := by
  have g := upper (inner (r x.length y.length) x y)
  rw [(innerSize _ _ _).1] at g
  exact g

theorem small :
    inc (blocks (low x y))≤2^bits x.length y.length := by
  have g := upper (blocks (low x y))
  rw [GuardBobbin.size,(direct x y).1,show 5*(5*mass x.length y.length)+2=bits x.length y.length
    by unfold bits;omega] at g
  exact g

theorem screened :
    increment x y%modulus (r x.length y.length)=inc (blocks (low x y)) := by
  let t := r x.length y.length
  let v := blocks (low x y)++blocks (zeros (t+1))
  have e : inc (inner t x y)=inc (blocks (low x y))+2^(5*v.length)*inc (pads (high x y)) := by
    rw [inner,sum,sum,blank,Nat.mul_zero,Nat.add_zero]
  have l : t+1≤5*v.length := by
    rw [List.length_append,GuardBobbin.size,GuardBobbin.size,zeros,List.length_replicate];omega
  have g : inc (blocks (low x y))<modulus t := by
    have f : inc (blocks (low x y))≤2^t := Nat.le_trans (small x y)
      (Nat.pow_le_pow_right (by decide) (gap _ _))
    unfold modulus;have := Nat.two_pow_pos t;omega
  change inc (inner t x y)%modulus t=_
  rw [e,show 5*v.length=t+1+(5*v.length-(t+1)) by omega,Nat.pow_add _ (t+1),
    Nat.pow_succ 2 t,Nat.mul_assoc (2^t*2),←modulus,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt g]

theorem test :
    increment x y%modulus (r x.length y.length)=0 ↔ true∉x := by
  rw [screened,emptyInc,←List.count_eq_zero,GuardBobbin.many,←empty x y]
  unfold A
  omega

end Rule30.Copper.GuardField
