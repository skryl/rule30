import Rule30.BobbinRelayRailTwentyThreeParallelFieldWriteDecision

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
After sixteen steps the entire western input of the receiver
is one cell carrying the chosen truth value and a fixed suffix.
The first fourteen rays supply the table index.
-/

namespace Field.Write.Decision
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x y s : Tape} {n i j k : Nat} {b c d pol z : Bool}

variable {a : Key} {v : Shape} {f : Table}

theorem beginning (a : Key) (c z : Bool) :
    examine 12 (low a) [] (firstTrace c z) (first a (shape c z))=true := by
  cases a <;> cases c <;> cases z <;> decide +kernel

theorem priorOk (a : Key) (p : Bool) (v : Shape) :
    examine 15 (high a p) [] (first a v) (prior a p).reverse=true := by
  cases a <;> cases p <;> cases v <;> decide +kernel

theorem routed (a : Key) (p : Bool) (v : Shape) :
    Repeat.manyBits (lead a v) (high a p) % 2^17=Resolve.present (choose a v ^^ p) := by
  cases a <;> cases p <;> cases v <;> decide +kernel

theorem emitted (a : Key) (v : Shape) (b : Bool) :
    examine 15 (Resolve.present b) [] (rest a v)
      (Resolve.next.reverse++Resolve.marker b)=true := by
  cases a <;> cases v <;> cases b <;> decide +kernel

theorem before (hn : 2≤n) (h : Future x n (firstTrace c z))
    (p : drop x n=material a pol s) :
    Future x (n+14) (first a (shape c z)) ∧
    Window x (n+14) 17 (high a pol).testBit ∧
    drop x (n+31)=Repeat.unscan (prior a pol) (Resolve.receiver s) := by
  rw [material] at p
  obtain ⟨w,t⟩ := Stage.unpack p
  obtain ⟨y,u⟩ := Stage.unpack t
  have l : 4≤(firstTrace c z).length := by cases c <;> cases z <;> decide
  have q := beginning a c z
  rw [past_irrelevant l _ _ _ (trace x n 4)] at q
  exact ⟨examine_ok (l:=12) hn w rfl h q,y,u⟩

theorem inlet (hn : 2≤n) (h : Future x (n+14) (first a v))
    (w : Window x (n+14) 17 (high a pol).testBit)
    (p : drop x (n+31)=Repeat.unscan (prior a pol) (Resolve.receiver s)) :
    let y := steps x 16
    Future y (n+14) (rest a v) ∧
    Window y (n+14) 17 (Resolve.present (choose a v ^^ pol)).testBit ∧
    drop y (n+31)=Resolve.receiver s := by
  have l : 4≤(first a v).length := by cases a <;> cases v <;> decide
  have q := priorOk a pol v
  rw [past_irrelevant l _ _ _ (trace x (n+14) 4)] at q
  have g := examine_ok (l:=15) (by omega) w rfl h q
  have b : trace (steps x 16) (n+31) 16=prior a pol := by
    rw [Future,List.reverse_reverse,List.length_reverse,
      show (prior a pol).length=16 by cases a <;> cases pol <;> rfl] at g
    exact g
  rw [first] at h
  obtain ⟨r,t⟩ := Live.split h
  have j : (lead a v).length=16 := by cases a <;> cases v <;> rfl
  rw [At,j] at r
  rw [j] at t
  dsimp only
  refine ⟨t,?_,by rw [Repeat.before,b,p,Repeat.packed]⟩
  intro i hi
  change drop (steps x 16) (n+14) i=_
  have u := fillLocalMany (x:=drop x (n+14)) (y:=(high a pol).testBit) w (lead a v) i hi
  rw [Repeat.before,r,u,Repeat.many_ok,←routed,Nat.testBit_mod_two_pow,decide_eq_true hi,
    Bool.true_and]

end Field.Write.Decision

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
