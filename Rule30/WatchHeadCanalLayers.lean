import Rule30.WatchHeadCanalParityWrite

/-! A four-bit substitution keeps the same cyclic table and phase
while adding one full unmarked generation. The coarse input is a
fixed stride of literal cells, with stride computed from length. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Latch.Parity.Layers
open Compass.Pulse (Word)

def letter (b : Bool) : Word := [false,!b,false,b]

def expand : Word → Word
  | [] => []
  | b::w => letter b++expand w

def stack : Nat → Word → Word
  | 0,w => w
  | d+1,w => expand (stack d w)

def stride (n : Nat) : Nat :=
  if _ : 0<n ∧ n%16=0 then 4*stride (n/4) else 1
termination_by n
decreasing_by omega

def read (w : Word) : Word :=
  let s := stride w.length
  List.ofFn fun i : Fin (w.length/s) => (w[s*(i.val+1)-1]?).getD false

theorem large (w : Word) : (expand w).length=4*w.length := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [expand,letter,ih];omega

theorem width (d : Nat) (w : Word) : (stack d w).length=4^d*w.length := by
  induction d with
  | zero => simp [stack]
  | succ d ih => rw [stack,large,ih,Nat.pow_succ',Nat.mul_assoc]

theorem pick (w : Word) (i : Nat) : (expand w)[4*i+3]?=w[i]? := by
  induction i generalizing w with
  | zero => cases w <;> rfl
  | succ i ih =>
    cases w with
    | nil => simp [expand]
    | cons b w =>
      rw [expand,show 4*(i+1)+3=4*i+3+4 by omega]
      exact ih w

theorem sample (d : Nat) (w : Word) (i : Nat) :
    (stack d w)[4^d*(i+1)-1]?=w[i]? := by
  induction d with
  | zero => simp [stack]
  | succ d ih =>
    rw [stack,Nat.pow_succ',Nat.mul_assoc]
    have l : 0<4^d*(i+1) := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
    rw [show 4*(4^d*(i+1))-1=4*(4^d*(i+1)-1)+3 by omega,pick,ih]

theorem factor (d : Nat) (w : Word) :
    stride (stack d (tape w)).length=4^d := by
  induction d with
  | zero => rw [stack,Parity.width,stride,dif_neg (by omega)]
  | succ d ih =>
    rw [stack,large,stride]
    have a : 0<4*(stack d (tape w)).length ∧ 4*(stack d (tape w)).length%16=0 := by
      rw [width,Parity.width,Nat.mul_comm (4^d),Nat.add_mul,Nat.mul_assoc 8]
      have t : 0<4^d := Nat.pow_pos (by decide)
      omega
    rw [dif_pos a,show 4*(stack d (tape w)).length/4=(stack d (tape w)).length by omega,
      ih,Nat.pow_succ']

theorem recover (d : Nat) (w : Word) : read (stack d (tape w))=tape w := by
  apply List.ext_getElem
  · simp only [read,List.length_ofFn]
    rw [factor,width,Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))]
  intro i hi hj
  simp only [read,List.getElem_ofFn,factor,sample,List.getElem?_eq_getElem hj,Option.getD_some]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Latch.Parity.Layers
