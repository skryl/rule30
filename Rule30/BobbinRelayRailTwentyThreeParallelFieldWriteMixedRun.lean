import Rule30.BobbinRelayRailTwentyThreeParallelFieldWriteMixed

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
An arbitrary mixed list executes by ordinary forward ticks. A legal prefix leaves every later instruction available. The 16-cell launcher differs only at ray 9 between the two initial values.
-/

namespace Field.Write.Mixed
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Rule30.Grid.Revisit.Visit.Quad.Pulse (writeC)
open Rule30.Grid.Revisit.Visit.Quad.Pulse.Switch (op)

variable {x y s : Tape} {n i j k q t r : Nat} {b c d sub : Bool}

abbrev Program := List Op

def widthOf : Program → Nat
  | [] => 0
  | a::p => a.size + widthOf p

def cost : Program → Nat
  | [] => 0
  | a::p => a.ticks + cost p

def load : Program → Tape → Tape
  | [],s => s
  | a::p,s => a.load (load p s)

def valid : Program → Nat → Prop
  | [],_ => True
  | a::p,q => a.legal q ∧ valid p (a.apply q)

def result : Program → Nat → Nat
  | [],q => q
  | a::p,q => result p (a.apply q)

theorem execute (p : Program) (hn : 2≤n) (h : Tally.Holds x n q) (g : drop x n=load p s)
    (l : valid p q) :
    Tally.Holds (steps x (cost p)) (n+widthOf p) (result p q) ∧
    drop (steps x (cost p)) (n+widthOf p)=s := by
  induction p generalizing x n q with
  | nil => exact ⟨h,g⟩
  | cons a p ih =>
    obtain ⟨e,w⟩ := a.run (s:=load p s) hn h g l.1
    rw [cost,widthOf,result,steps_add,←Nat.add_assoc]
    exact ih (by omega) e w l.2

theorem compose (p a : Program) (s : Tape) : load (p++a) s=load p (load a s) := by
  induction p with
  | nil => rfl
  | cons b p ih => rw [List.cons_append,load,ih,load]

def seed (p : Program) (b : Bool) (s : Tape) := Machine.Fixed.supply 0 b (load p s)

theorem start (p : Program) (b : Bool) (s : Tape) :
    Tally.Holds (seed p b s) 16 b.toNat ∧ drop (seed p b s) 16=load p s := by
  rw [bare]
  exact Machine.Fixed.start 0 b (load p s)

theorem run (p : Program) (b : Bool) (s : Tape) (l : valid p b.toNat) :
    let x := steps (seed p b s) (cost p)
    Tally.Holds x (16+widthOf p) (result p b.toNat) ∧ drop x (16+widthOf p)=s :=
  execute p (by decide) (start p b s).1 (start p b s).2 l

theorem independent (p : Program) (b : Bool) (s : Tape) (i : Nat) :
    seed p b s i=if i=9 then b else seed p false s i := by
  have h : ∀b : Bool, ∀j : Fin 16,(Field.head b).testBit j.val=
      if j.val=9 then b else (Field.head false).testBit j.val := by
    decide +kernel
  unfold seed Machine.Fixed.supply
  by_cases l : i<16
  · rw [Rec.concat,Rec.concat,if_pos l,if_pos l]
    exact h b ⟨i,l⟩
  rw [Rec.concat,Rec.concat,if_neg l,if_neg l,if_neg (by omega)]

end Field.Write.Mixed

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
