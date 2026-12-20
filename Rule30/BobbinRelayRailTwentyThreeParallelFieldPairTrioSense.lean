import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrioRun

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
The cell four rays into either record tests for zero at tick twelve.
The same orbit keeps executing. Two samples on the marker ray
read the register after all pulses have passed.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Trio

variable {u v z : Trace} {w y : Tape → Tape} {m l j : Nat}

variable {a : Mode} {c : Bool}

def openWord : Mode → Trace
  | 0 => digits "1202020212212"
  | 1 => digits "1202020122012"
  | _ => digits "1202021201212"

theorem first : ∀c b : Bool,∀s : Tape,∀i<5,record c b s i=Nat.testBit 8 i := by
  have r : ∀b : Bool,∀i : Fin 5,(Write.code (!b)).testBit i.val=Nat.testBit 8 i.val :=
    by decide +kernel
  intro c b s i l
  have e (s : Tape) : Write.load (!b) s i=Nat.testBit 8 i := by
    rw [Write.load,Rec.concat,if_pos (by omega)]
    exact r b ⟨i,l⟩
  cases c <;> exact e _

def zero (x : Tape) (n : Nat) := steps x 12 (n+4)

theorem sense (hn : 2≤n) (h : State x n i a) (d : drop x n=record c b s) :
    zero x n=decide (i=0) := by
  have w : Window x n (3+2) (Nat.testBit 8) := fun k l => (congrFun d k).trans (first c b s k l)
  cases i with
  | zero =>
    have u : Mark x n (token a) := by rw [←representation];exact h.launch
    have e : ∀a : Mode,cert (token a) (openWord a) 3 8=true ∧
      (openWord a)[12]?=some hot := by decide +kernel
    have p : Mark x (n+4+1) (openWord a) := cert_ok hn u w (e a).1
    exact Field.extract p 12 (e a).2
  | succ i =>
    have p : Distance x n 1 := by
      rw [show i+1=1+i by omega] at h
      exact h.initial.split.1
    have z : Mark x (n+4+1) (digits "1202020122021") :=
      cert_ok hn ⟨p.future⟩ w (by decide +kernel)
    exact Field.extract (q:=warm) z 12 rfl

def reading (x : Tape) (n : Nat) := (steps x 6 (n-1),steps x 2 (n-1))

theorem read (hn : 2≤n) (h : State x n i a) :
    reading (steps x (12*i)) n=(decide (a≠0),decide (a=2)) := by
  have e : ∀a : Mode,((token a)[6]?.map Carry.bit=some (decide (a≠0))) ∧
    ((token a)[2]?.map Carry.bit=some (decide (a=2))) := by decide +kernel
  have u : Mark (steps x (12*i)) (n-1+1) (token a) := by
    rw [Nat.sub_add_cancel (by omega),←representation]
    exact h.launch
  have lift {r : Option Carry} {b : Bool} (h : r.map Carry.bit=some b) :
      ∃p : Carry,r=some p ∧ p.bit=b := by
    cases r with
    | none => contradiction
    | some p => exact ⟨p,rfl,Option.some.inj h⟩
  obtain ⟨p,f,s⟩ := lift (e a).1
  obtain ⟨q,g,t⟩ := lift (e a).2
  rw [reading,Field.extract u 6 f,Field.extract u 2 g,s,t]

end Trio

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
