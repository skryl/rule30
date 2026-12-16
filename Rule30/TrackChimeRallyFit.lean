import Rule30.TrackChimeRallyCode

namespace Rule30.TrackChime.Rally
open Rule30.DoubleRelay.Bobbin.Track hiding frame
open Rule30.DoubleRelay.Bobbin
open Rule30.HiddenTile.Ivy.Fifo (Word)
open Rule30.Quick.Seven.Library
open Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1024
set_option maxRecDepth 6000
open Weave (Machine State)

/-! A suffix calculated entirely from the common inactive
prefix. The first output has one spare slot of length three.
With no insertion, a second projection preserves a live bit. -/

def S (m : Nat) := 2^(2*m)
def Room (x : Word) (m : Nat) := 8*(x.length+5)≤S m
def align (x : Word) := (5-(output x).length%4)%4
def y (x : Word) := output (x++Z (align x))
def correction (x : Word) := 3-(output (sel (y x))).length%4
def zeros (x : Word) := align x+4*correction x
def A (x : Word) := output (x++Z (zeros x))
def B (x : Word) := output (sel (A x))
def u (x : Word) := (sel (A x)).length
def p (x : Word) := ((B x).length-1-u x)/3
def b (x : Word) (m : Nat) := S m-p x
def c (x : Word) (m : Nat) := 2*S m-1-u x-b x m
def route (x : Word) (m : Nat) :=
  Z (zeros x) ++ List.replicate (b x m) true ++ Z (4*c x m)

variable (x : Word) (m : Nat)

theorem factor : S (m+1)=S m*4 := by rw [S,S,Nat.mul_succ,Nat.pow_add]

theorem residue : S m%3=1 := by
  induction m with
  | zero => decide
  | succ m ih => rw [factor];omega

theorem ample : Room x (8*(x.length+5)) := by
  unfold Room S
  have := Nat.lt_two_pow_self (n:=2*(8*(x.length+5)))
  omega

theorem side (h : Room x m) : S m%4=0 ∧ 40≤S m := by
  unfold Room at h
  cases m with
  | zero => have : S 0=1 := rfl;omega
  | succ m => rw [factor] at *;omega

theorem aligned : (y x).length%4=1 := by
  rw [y,carry,blank,List.length_append,Z_length,align]
  omega

theorem finish : A x=y x ++ Z (4*correction x) := by
  rw [A,zeros,Z_add,←List.append_assoc,carry,blank];rfl

theorem count :
    (A x).length=4*u x+1 ∧ u x≤x.length+4 ∧ (B x).length%4=3 := by
  have z : zeros x≤15 := by unfold zeros correction align;omega
  have v : (A x).length≤4*x.length+16 := by
    rw [A,carry,blank,List.length_append,Z_length,output,List.length_cons]
    have := size x
    omega
  have e : (A x).length%4=1 := by
    rw [finish,List.length_append,Z_length]
    have := aligned x;omega
  have n : u x=((A x).length+4-1-2)/4 := pick_length _ _ _
  refine ⟨by omega,by omega,?_⟩
  rw [B,finish,sel_extra _ (aligned x),carry,blank,List.length_append,Z_length,correction]
  omega

theorem total : (B x).length=1+u x+3*p x ∧ p x≤u x := by
  have := size (sel (A x))
  unfold p u B
  rw [output,List.length_cons]
  omega

theorem valid (h : Room x m) :
    u x+b x m+c x m+1=2*S m ∧ p x+b x m=S m ∧
      (B x).length≤2*S m ∧ 2*S m<(B x).length+4*b x m := by
  have := total x
  have := count x
  unfold Room at h
  unfold c b
  omega

theorem first : output (x++route x m)=A x ++ train (b x m) ++ Z (4*c x m) := by
  rw [route,←List.append_assoc,←List.append_assoc,carry,carry,blank];rfl

theorem width (h : Room x m) :
    (output (x++route x m)).length=8*S m-3 := by
  rw [first,List.length_append,List.length_append,train_size,Z_length,(count x).1]
  have := valid x m h
  omega

theorem second : output (sel (output (x++route x m)))=B x ++ train (b x m) ++ Z (c x m) := by
  have t : (A x).length%4=1 := by have := count x;omega
  rw [first,sel_extra _ (by rw [List.length_append,train_size];omega),
    sel_train _ t,carry,carry,blank];rfl

theorem wide (h : Room x m) :
    (output (sel (output (x++route x m)))).length=5*S m := by
  rw [second,List.length_append,List.length_append,train_size,Z_length,(total x).1]
  have := valid x m h
  omega

theorem marked (h : Room x m) :
    (output (sel (output (x++route x m))))[2*S m]?=some true := by
  have t := valid x m h
  have d := (count x).2.2
  have := side x m h
  rw [second,List.getElem?_append_left (by rw [List.length_append,train_size];omega),
    List.getElem?_append_right (by omega)]
  exact train_one _ _ (by omega) (by omega)

end Rule30.TrackChime.Rally
