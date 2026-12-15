import Rule30.CompassQueueFlareCoupleTest

/-! A generic bound on elapsed moving time when the first mark
is known to occur within a length-dependent number of source steps.
All bounds are independent of the values of the bits. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Couple
open Pulse (Word)
open CTS (Config initial next)
open Focus.Path (seed state elapsed)
open Plan (Target)
open ForwardLoom.Switch (applyTo Command)

variable (p : Target)

def period := (seed p.prog).P
def stamp (w : Word) (i : Nat) := period p * elapsed p.prog w i
def maximum (n k : Nat) := period p * 2^(3*k+3*(n+p.width*k))

theorem increase (s : Config p.prog) : (next s).tape.length≤s.tape.length+p.width := by
  have h := p.fits s.phase
  cases e : s.tape with
  | nil => simp [next,e]
  | cons b v => cases b <;> simp [next,e] <;> omega

theorem sizeAt (w : Word) (i : Nat) :
    (state p.prog w i).tape.length≤w.length+p.width*i := by
  induction i with
  | zero => simp [state,iterateSource,initial]
  | succ i ih =>
    rw [Focus.Path.successor,Nat.mul_succ]
    have h := increase p (state p.prog w i)
    omega

theorem bounded (w : Word) (i k : Nat) (e : i≤k) : stamp p w i≤maximum p w.length k := by
  have h := sizeAt p w i
  have g := Nat.mul_le_mul_left p.width e
  have a := (Queue.range (3*i) (state p.prog w i).tape).2
  have d : Queue.limit (3*i) (state p.prog w i).tape≤3*k+3*(w.length+p.width*k) := by
    unfold Queue.limit
    omega
  apply Nat.mul_le_mul_left
  exact Nat.le_trans (Nat.sub_le ..) (Nat.le_trans a
    (Nat.pow_le_pow_right (by decide : 0<(2:Nat)) d))

structure Scheme where
  bound : Nat → Nat
  commands : Word → List Command
  init : Register
  complete : ∀ w, Halts next p.marked (initial p.prog w) ↔
    (commands w).foldl applyTo init=.first
  byBound : ∀ w, Halts next p.marked (initial p.prog w) →
    ∃ i<bound w.length,p.marked (state p.prog w i)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Couple
