import Rule30.BobbinRelayRailTwentyThreeParallelFieldWakeSignal

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Every finite setup uses the same 152-ray periodic gain material.
The explicit upper bound costs one more period per preparation
tick. It depends only on the shape of the finite program.
-/

namespace Field.Wake.Pipeline
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Machine Machine.Finite

variable {x : Tape} {n : Nat}

theorem reserveTail (k : Nat) (h : drop x n=stock) :
    drop (reserve k x) (n+152*(12*k))=stock := by
  have e : (stack k).length=12*k := train_size k
  have g := Wake.restore h (stack k) (by rw [e];omega)
  rw [e] at g
  exact g

theorem digit (a b : Bool) (m : Mode) (h : drop x n=stock) :
    drop (beforeStep a b m x) (800+(n+152*540))=stock := by
  rw [beforeStep,Rec.split,←(shape a b m).2,Machine.Finite.later]
  exact reserveTail 45 h

theorem compare (b : Bool) (h : drop x n=stock) :
    drop (Select.load b x) (72+(n+152*48))=stock := by
  have e : drop (prefixTape Select.finish (reserve 3 x)) (56+(n+152*36))=stock := by
    rw [Rec.split,←show width Select.finish=56 by rfl,Machine.Finite.later]
    exact reserveTail 3 h
  have l : (Select.lead b).length=12 := by cases b <;> rfl
  have u := Wake.restore e (Select.lead b) (by rw [l])
  rw [l] at u
  rw [Select.load,show 72+(n+152*48)=16+((56+(n+152*36))+152*12) by omega,Rec.split,Rec.tail]
  exact u

theorem modeTail (test : Bool) (h : drop x n=stock) :
    drop (mode test x) (90+(n+152*60))=stock := by
  have e : drop (prefixTape plate (reserve 5 x)) (90+(n+152*60))=stock := by
    rw [Rec.split,←show width plate=90 by rfl,Machine.Finite.later]
    exact reserveTail 5 h
  cases test
  · exact e
  funext j
  rw [drop,sameTail x (by omega)]
  exact congrFun e j

theorem all (p : Script) (h : drop x n=stock) :
    drop (Machine.Finite.emit p x) (widthOf p+(n+152*cost p))=stock := by
  induction p with
  | nil => simpa [Machine.Finite.emit,widthOf,cost] using h
  | cons o p ih =>
    rw [Machine.Finite.emit,widthOf,cost,show o.size+widthOf p+(n+152*(o.ticks+cost p))=
      o.size+((widthOf p+(n+152*cost p))+152*o.ticks) by omega]
    cases o
    · exact digit _ _ _ ih
    · exact compare _ ih

def bound (p : Script) := 1778+widthOf p+152*(cost p+1188)

theorem exterior (p : Script) (c test : Bool) :
    drop (setup p c test) (bound p)=stock := by
  have a : drop stock 0=stock := by funext i;rw [drop,Nat.zero_add]
  have b := digit false false .up (compare false a)
  have d := digit true true .hold (modeTail test b)
  have e := all p d
  rw [setup,bound,show 1778+widthOf p+152*(cost p+1188)=16+
    (widthOf p+((800+((90+((800+((72+(0+152*48))+152*540))+152*60))+152*540))
      +152*cost p)) by omega,Rec.split,Rec.tail]
  exact e

end Field.Wake.Pipeline

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
