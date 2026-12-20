import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairCompile

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
One identity pass followed by eight generators realizes an arbitrary simultaneous update. Every program prefix returns to the same two-bit interface, at the same tick and ray for all inputs.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

def chain : List Gate → Tape → Tape
  | [],s => s
  | g::w,s => g.load (chain w s)

theorem drive (w : List Gate) (hn : 2≤n) (a : Mark x n (label p)) (d : drop x n=chain w s) :
    let y := steps x (56*w.length)
    let m := n+83*w.length
    Mark y m (label (enter w p)) ∧ drop y m=s := by
  induction w generalizing x n p with
  | nil => exact ⟨a,d⟩
  | cons g w ih =>
    obtain ⟨u,t⟩ := g.run (s:=chain w s) hn a d
    dsimp only
    rw [List.length_cons,Nat.mul_succ,Nat.mul_succ,Nat.add_comm _ 56,Nat.add_comm _ 83,
      steps_add,←Nat.add_assoc,enter]
    exact ih (by omega) u t

def instruction (f : Table) (s : Tape) := Gate.read.load (chain (compile f) s)

theorem advance (f : Table) (hn : 2≤n) (a : Mark x n (label p))
    (d : drop x n=instruction f s) :
    exposed x n=p ∧ Mark (steps x 504) (n+747) (label (f p)) ∧
    drop (steps x 504) (n+747)=s := by
  rw [instruction] at d
  obtain ⟨u,t⟩ := Gate.read.run hn a d
  rw [Gate.update] at u
  have g := drive (compile f) (by omega) u t
  dsimp only at g
  rw [length,correct,←steps_add,Nat.add_assoc] at g
  exact ⟨observe a d,g⟩

abbrev Program := List Table

def result : Program → Table
  | [],p => p
  | f::w,p => result w (f p)

def load : Program → Tape → Tape
  | [],s => s
  | f::w,s => instruction f (load w s)

theorem execute (w : Program) (hn : 2≤n) (a : Mark x n (label p)) (d : drop x n=load w s) :
    let y := steps x (504*w.length)
    let m := n+747*w.length
    Mark y m (label (result w p)) ∧ drop y m=s := by
  induction w generalizing x n p with
  | nil => exact ⟨a,d⟩
  | cons f w ih =>
    obtain ⟨_,u,t⟩ := advance (s:=load w s) f hn a d
    dsimp only
    rw [List.length_cons,Nat.mul_succ,Nat.mul_succ,Nat.add_comm _ 504,Nat.add_comm _ 747,
      steps_add,←Nat.add_assoc,result]
    exact ih (by omega) u t

theorem compose (u v : Program) (s : Tape) : load (u++v) s=load u (load v s) := by
  induction u with
  | nil => rfl
  | cons f u ih => rw [List.cons_append,load,load,ih]

def board (w : Program) (p : Bits) (s : Tape) := seed p (load w (Gate.read.load s))
def time (k : Nat) := 62+504*k
def ray (k : Nat) := 108+747*k

theorem here (u v : Program) (p : Bits) (s : Tape) :
    let y := steps (board (u++v) p s) (time u.length)
    Mark y (ray u.length) (label (result u p)) ∧
    drop y (ray u.length)=load v (Gate.read.load s) := by
  rw [board,compose,time,steps_add]
  obtain ⟨a,g⟩ := start p (load u (load v (Gate.read.load s)))
  exact execute u (by decide) a g

theorem readout (u v : Program) (p : Bits) (s : Tape) :
    exposed (steps (board (u++v) p s) (time u.length)) (ray u.length)=result u p := by
  obtain ⟨a,g⟩ := here u v p s
  cases v with
  | nil => exact observe a g
  | cons f v =>
    rw [load,instruction] at g
    exact observe a g

theorem output (u v : Program) (p : Bits) (s : Tape) :
    let x := row (board (u++v) p s)
    let t := 70+504*u.length
    let j : Int := -40-243*↑u.length
    Rule30.run x t j=(result u p).1 ∧ Rule30.run x t (j-1)=(result u p).2 := by
  have e := physical (readout u v p s)
  unfold time ray at e
  dsimp only
  rw [show 62+504*u.length+8=70+504*u.length by omega,
    show (↑(70+504*u.length:Nat)-↑(108+747*u.length+2:Nat):Int)= -40-243*↑u.length by omega,
    show (↑(70+504*u.length:Nat)-↑(108+747*u.length+3:Nat):Int)= -40-243*↑u.length-1 by omega] at e
  exact e

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
