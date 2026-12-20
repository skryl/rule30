import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairMeterStream

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
A count is physical latency. The ordinary clock sees the signed balance relative to 101 pulses per command. There is no legality restriction on intervening commands or prefixes for the first-arrival result.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Meter

variable {x : Tape} {n i j k : Nat} {p : Bits} {a : Program}

def pair (a : Program) (p : Bits) : Nat → Bits
  | 0 => p
  | j+1 => (a j).move (pair a p j)

def date (a : Program) (p : Bits) : Nat → Nat
  | 0 => 0
  | j+1 => date a p j+(a j).gain (pair a p j)

def balance (a : Program) (p : Bits) (j : Nat) : Int := date a p j-101*(j:Int)
def ray (j : Nat) := 108+1854*j
def instant (k : Nat) := 77+12*k
def site (j k : Nat) : Int := -41+12*(k:Int)-1854*(j:Int)
def read (a : Program) (p : Bits) (j k : Nat) :=
  Rule30.run (row (board a p)) (instant k) (site j k)

theorem change (a : Program) (p : Bits) (j : Nat) :
    balance a p (j+1)=balance a p j+((a j).select (pair a p j)).val-1 := by
  unfold balance
  rw [date,Key.gain]
  omega

theorem before (a : Program) (p : Bits) (j : Nat) :
    let y := steps (board a p) 62
    State y (ray j) (date a p j) (pair a p j) ∧ drop y (ray j)=feed a j := by
  induction j with
  | zero =>
    obtain ⟨h,d⟩ := start p (feed a 0)
    exact ⟨⟨rfl,h⟩,d⟩
  | succ j ih =>
    obtain ⟨h,d⟩ := ih
    rw [expose a j] at d
    have b := (a j).raw (by unfold ray;omega) h d
    have c := endStock d
    rw [Key.footprint] at c
    rw [show ray (j+1)=ray j+1854 by unfold ray;omega]
    exact ⟨b,c⟩

theorem arrival (a : Program) (p : Bits) (j k : Nat) (h : k≤date a p j) :
    let y := steps (board a p) (62+12*k)
    State y (ray j) (date a p j-k) (pair a p j) ∧
    drop y (ray j)=feed a j ∧ read a p j k=decide (k=date a p j) := by
  obtain ⟨g,d⟩ := before a p j
  have b : State (steps (board a p) 62) (ray j) (k+(date a p j-k)) (pair a p j) := by
    rwa [Nat.add_sub_of_le h]
  have f := b.delay
  have e := b.initial.split.1.stock d (stable a j)
  rw [←steps_add] at e f
  refine ⟨f,e,?_⟩
  rw [ready a j] at e
  have u := f.zero (by unfold ray;omega) ((a j).open e)
  have r : atTime (board a p) ((62+12*k)+15) (ray j+10)=decide (k=date a p j) := by
    rw [run_eq,steps_add]
    simp only [show k=date a p j ↔ date a p j-k=0 by omega]
    exact u
  simp only [atTime,Cascade.frame,Int.zero_add] at r
  rw [show 62+12*k+15=instant k by unfold instant;omega,
      show (↑(instant k)-↑(ray j+10:Nat):Int)=site j k by unfold instant ray site;omega] at r
  exact r

theorem first (a : Program) (p : Bits) (j : Nat) :
    (∀k<date a p j, read a p j k=false) ∧ read a p j (date a p j)=true := by
  constructor
  · intro k h
    rw [(arrival a p j k (by omega)).2.2,decide_eq_false (by omega)]
  rw [(arrival a p j _ (Nat.le_refl _)).2.2,decide_eq_true (by rfl)]

theorem tick (a : Program) (p : Bits) (j : Nat) (h : 0≤balance a p j) :
    let y := steps (board a p) (62+1212*j)
    State y (ray j) (balance a p j).toNat (pair a p j) ∧ drop y (ray j)=(a j).load (feed a (j+1)) ∧
    Rule30.run (row (board a p)) (77+1212*j) (-41-642*(j:Int))=decide (balance a p j=0) := by
  have z := arrival a p j (101*j) (by unfold balance at h;omega)
  dsimp only [read,instant,site] at z
  rw [show 12*(101*j)=1212*j by omega,
    show date a p j-101*j=(balance a p j).toNat by unfold balance;omega,
    show (-41+12*↑(101*j:Nat)-1854*↑j:Int)= -41-642*(j:Int) by omega,
    ready a j] at z
  simp only [show 101*j=date a p j ↔ balance a p j=0 by unfold balance;omega] at z
  exact z

end Meter

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
