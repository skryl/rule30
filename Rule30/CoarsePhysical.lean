import Rule30.CoarseVisible

/-! The triangular action is exactly the ordinary cellular automaton
sampled on a block moving at speed one to the right. -/
namespace Rule30.Coarse
open Arithmetic (Tape Transform Signal Agree Unitriangular iterate iterate_add)
open BlockTrace (Local Blind SameAt window)
open Controlled (put put_here put_other)

variable {α : Type} {m n p t i j k : Nat} {d : Tape → α} {x y z : Tape}

abbrev Rule := Bool → Bool → Bool → Bool

def left (g : Corner) : Rule := fun a b c => a ^^ gate g b c

def run (f : Rule) (x : Row) : Nat → Row
  | 0 => x
  | t+1 => fun i => f (run f x t (i-1)) (run f x t i) (run f x t (i+1))

theorem run_add (f : Rule) (x : Row) (t u : Nat) :
    run f x (t+u)=run f (run f x t) u := by
  induction u with
  | zero => rfl
  | succ u ih =>
    change run f x ((t+u)+1)=run f (run f x t) (u+1)
    rw [run,run,ih]

def join (z x : Tape) : Row := fun i =>
  if 0<i then z (i-1).toNat else x (-i).toNat

variable (g : Corner) (z x : Tape)

theorem exterior (t i : Nat) :
    run (left g) (join z x) t (t+1+(i:Int))=field g z t i := by
  induction t generalizing i with
  | zero =>
    simp only [run,join,field]
    rw [if_pos (by omega),show (((0:Nat):Int)+1+(i:Int)-1).toNat=i by omega]
  | succ t ih =>
    simp only [run,left,field]
    rw [←ih i,←ih (i+1),←ih (i+2)]
    congr 2 <;> first | omega | (congr 1 <;> omega)

theorem frame (t : Nat) :
    window (run (left g) (join z x) t) t=motion g z t x := by
  induction t with
  | zero =>
    funext i
    simp only [window,run,join,motion]
    rw [if_neg (by omega),show (-(((0:Nat):Int)-(i:Int))).toNat=i by omega]
    rfl
  | succ t ih =>
    let a := run (left g) (join z x) t
    have w (i : Nat) : a (t-(i:Int))=motion g z t x i := congrFun ih i
    have e (j : Nat) : a (t+1+(j:Int))=field g z t j := exterior g z x t j
    funext i
    change left g (a (↑(t+1)-(i:Int)-1)) (a (↑(t+1)-(i:Int))) (a (↑(t+1)-(i:Int)+1))=_
    match i with
    | 0 =>
      change _ = (motion g z t x 0 ^^ gate g (field g z t 0) (field g z t 1))
      rw [←w 0,←e 0,←e 1]
      unfold left
      congr 2 <;> first | omega | (congr 1 <;> omega)
    | 1 =>
      change _ = (motion g z t x 1 ^^ gate g (motion g z t x 0) (field g z t 0))
      rw [←w 1,←w 0,←e 0]
      unfold left
      congr 2 <;> first | omega | (congr 1 <;> omega)
    | i+2 =>
      change _ = (motion g z t x (i+2) ^^ gate g (motion g z t x (i+1)) (motion g z t x i))
      rw [←w (i+2),←w (i+1),←w i]
      unfold left
      congr 2 <;> first | omega | (congr 1 <;> omega)

end Rule30.Coarse
