import Rule30.BobbinRelayRailTwentyThreeParallelSocketCarry

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
A full adder. Its two operand fields are disjoint. They meet an
arbitrary carry from upstream. The sum appears on ray 6 after four
ticks. The next carry appears on ray 20 after twelve ticks with
the same boundary history for all eight inputs.
-/

namespace Ripple
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

def code (a b : Bool) :=
  (0xf8b7e ^^^ (if a then 0xd6 else 0)) ^^^ (if b then 0xda20 else 0)

theorem independent : (0xd6 &&& 0xda20 : Nat)=0 := by decide

theorem fields (a b : Bool) :
    (code a b).testBit 1=(!a) ∧ (code a b).testBit 5=(!b) := by
  cases a <;> cases b <;> decide +kernel

def history := digits "022102212002"
def load (a b : Bool) (s : Tape) :=
  Rec.concat (code a b).testBit 20 (Repeat.unscan history s)

def block (c a b : Bool) := 2*code a b+c.toNat

def evolve (s : Strip) : Nat → Strip
  | 0 => s
  | t+1 => Range.advance (evolve s t)

theorem evolve_ok {x : Tape} {n l : Nat} {s : Strip}
    (h : Range.Inside x n l s) (t : Nat) : Range.Inside (steps x t) n l (evolve s t) := by
  induction t with
  | zero => exact h
  | succ t ih => exact ih.step

def verify (c a b : Bool) :=
  let z := Range.pack (block c a b) 19
  free 19 z history.reverse &&
    Range.readCell (evolve z 4) 6 == (sum c a b,!sum c a b) &&
    Range.readCell (evolve z 12) 20 == (Parallel.carry c a b,!Parallel.carry c a b)

theorem verified (c a b : Bool) : verify c a b=true := by
  cases c <;> cases a <;> cases b <;> decide +kernel

variable {x s : Tape} {n : Nat} {a b : Bool}

theorem packed (d : drop x (n+1)=load a b s) :
    Window x n 21 (block (x n) a b).testBit := by
  have t (a b c : Bool) (j : Fin 20) :
      (code a b).testBit j.val=(block c a b).testBit (j.val+1) := by
    decide +revert +kernel
  intro i hi
  match i with
  | 0 => rw [Nat.add_zero];cases x n <;> cases a <;> cases b <;> rfl
  | i+1 =>
    rw [show n+(i+1)=n+1+i by omega]
    change drop x (n+1) i=_
    rw [d,load,Rec.concat,if_pos (by omega)]
    exact t _ _ _ ⟨i,by omega⟩

theorem add (hn : 2≤n) (d : drop x (n+1)=load a b s) :
    steps x 4 (n+6)=sum (x n) a b ∧
    steps x 12 (n+20)=Parallel.carry (x n) a b ∧
    drop (steps x 12) (n+21)=s := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 2 j] at d ⊢
  have p := Range.inside (l:=19) (packed d)
  have v := verified (x (j+2)) a b
  simp only [verify,Bool.and_eq_true,beq_iff_eq] at v
  have forced (a b : Bool) (h : Growth.fits (a,!a) b=true) : b=a := by
    cases a <;> cases b <;> revert h <;> decide
  have t := free_ok p v.1.1
  rw [Future,List.reverse_reverse,List.length_reverse] at t
  change trace (steps x 12) (j+2+21) 12=history at t
  have q := evolve_ok p 4 6 (by decide)
  have r := evolve_ok p 12 20 (by decide)
  rw [v.1.2] at q
  rw [v.2] at r
  refine ⟨forced _ _ q,forced _ _ r,?_⟩
  rw [Repeat.before,t,show j+2+21=j+2+1+20 by omega,Rec.split,d,load,Rec.tail,Repeat.packed]

end Ripple

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
