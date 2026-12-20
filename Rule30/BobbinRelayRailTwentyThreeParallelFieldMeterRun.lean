import Rule30.BobbinRelayRailTwentyThreeParallelFieldMeter

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
The three readings are ordinary sites of a single orbit. The zero
test has a fixed schedule, independent of the current count and of
the arithmetic answer. The sum and carry are sampled when the marker
passes, twelve ticks later for every pulse preceding it.
-/

namespace Field.Meter
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable (a b : Bits) (f : Program) (c : Bool)

def value : Nat → Nat
  | 0 => 0
  | j+1 => update (value j) (f j) (out c a b j)

def Safe (k : Nat) := ∀j<k, Legal (value a b f c j) (f j) (out c a b j)

def zero (x : Row) (j : Nat) := Rule30.run x (540*j+9) (-7-260*↑j)
def data (x : Row) (j i : Nat) := Rule30.run x (540*j+(12*i+351)) (-172-260*↑j+12*↑i)
def bit (x : Row) (j i : Nat) := Rule30.run x (540*j+(12*i+6)) (-9-260*↑j+12*↑i)

theorem position (j : Nat) (h : Safe a b f c j) :
    Running (steps (tape a b f c) (540*j)) (16+800*j) (value a b f c j) (carries c a b j) ∧
    drop (steps (tape a b f c) (540*j)) (16+800*j)=supply a b f j := by
  induction j with
  | zero => exact launch a b f c
  | succ j ih =>
    have p := ih (fun k l => h k (by omega))
    have g := Field.next (by omega) p.1 (p.2.trans (unpack _ _ _ _))
      (steady _ _ _ _) (h j (by omega))
    rw [Nat.mul_succ,Nat.mul_succ,←Nat.add_assoc,steps_add,value,carries]
    exact g

theorem test (j : Nat) (h : Safe a b f c j) :
    zero (row (tape a b f c)) j=(value a b f c j==0) := by
  obtain ⟨p,t⟩ := position a b f c j h
  have e := zeroAt p (t.trans (unpack _ _ _ _))
  rw [←steps_add,←run_eq] at e
  simp only [atTime,Cascade.frame,Int.zero_add] at e
  rw [zero,show (-7:Int)-260*↑j=↑(540*j+9:Nat)-↑(16+800*j:Nat) by omega]
  exact e

theorem read (j : Nat) (h : Safe a b f c j) :
    let k := value a b f c j
    let x := row (tape a b f c)
    data x j k=out c a b j ∧ bit x j k=carries c a b j := by
  dsimp only
  obtain ⟨p,t⟩ := position a b f c j h
  have e := result (by omega) p (t.trans (unpack _ _ _ _)) (steady _ _ _ _)
  have m := p.mark
  rw [show 16+800*j=15+800*j+1 by omega] at m
  have g := stored m
  rw [←steps_add,←run_eq] at e
  rw [←steps_add,←steps_add,←run_eq] at g
  simp only [atTime,Cascade.frame,Int.zero_add] at e g
  let k := value a b f c j
  rw [data,bit,
      show (-172:Int)-260*↑j+12*↑k=↑(540*j+(12*k+351):Nat)-↑(16+800*j+507:Nat) by omega,
      show (-9:Int)-260*↑j+12*↑k=↑(540*j+(12*k+6):Nat)-↑(15+800*j:Nat) by omega]
  exact ⟨e,g⟩

end Field.Meter

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
