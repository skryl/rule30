import Rule30.SelectorWeightedFinite
import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystalStation

/-!
The address and a flag determine a stationary countdown. A fixed
sampling interval suffices to see the first low, with the same
zero backgrounds for every arity. A finite deadline is chosen from
the weights only. No bound on a universal program is implied.
-/
namespace Rule30.Selector.Weighted
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Field.Write
open TwentyThree.ArrayBit.Parallel.Ripple (history)
set_option maxHeartbeats 2000000
set_option maxRecDepth 9000
set_option Elab.async false
set_option exponentiation.threshold 2048

variable {x y s a : Tape} {n i j k m u r : Nat} {b c d : Bool} {w : List Nat}
open Grid.Revisit.Visit
open Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane
open Ruler (frame)
open Three (western)
open Quad.Pulse.Beat.Toggle.Meet (fence)

namespace Timer

def weights (w : List Nat) := 1 :: w.map (28 * ·)
def value (w : List Nat) (a : Tape) := total w (drop a 1)
def setup := Crystal.load Crystal.stock
def radius (w : List Nat) := 716+984*w.sum
def start (w : List Nat) := ticks (weights w)+539
def place (w : List Nat) : Int := ↑(ticks (weights w))-↑(cut (weights w)+177:Nat)
def row (w : List Nat) (a : Tape) := finite (weights w) a setup (radius w)

theorem limited (w : List Nat) (a : Tape) : total w a≤w.sum := by
  induction w generalizing a with
  | nil => simp [total]
  | cons m w ih =>
    rw [total,List.sum_cons]
    exact Nat.add_le_add (by cases a 0 <;> simp) (ih _)

theorem stretch (w : List Nat) (a : Tape) : total (w.map (28 * ·)) a=28*total w a := by
  induction w generalizing a with
  | nil => simp [total]
  | cons m w ih =>
    rw [List.map_cons,total,total,ih,Nat.mul_add,Nat.mul_assoc]

theorem issue (w : List Nat) (a : Tape) :
    Crystal.source (steps (seed (weights w) a (Reset.setup setup)) (ticks (weights w)))
      (cut (weights w)) (7*value w a) (a 0) ∧
    drop (steps (seed (weights w) a (Reset.setup setup)) (ticks (weights w)))
      (cut (weights w))=setup := by
  have p := prepared (weights w) a setup
  have q : total (weights w) a=4*(7*value w a)+(a 0).toNat := by
    rw [weights,total,stretch,value]
    omega
  rw [q] at p
  exact p

theorem sample (w : List Nat) (a : Tape) (l : j≤value w a) :
    Rule30.run (row w a) (start w+984*j) (place w)=
      (!(a 0) || decide (j<value w a)) := by
  obtain ⟨q,d⟩ := issue w a
  have u := Crystal.stationary (by unfold cut;omega) q d l
  have h : j≤w.sum := Nat.le_trans l (limited w (drop a 1))
  rw [row,start,Nat.add_assoc,show place w=
    ↑(ticks (weights w)+(539+984*j):Nat)-↑(cut (weights w)+716+984*j:Nat)
    by unfold place;omega,tap _ _ _ _ _ (by unfold radius;omega),steps_add]
  exact u

theorem first (w : List Nat) (a : Tape) (h : a 0=true) :
    (∀j<value w a,Rule30.run (row w a) (start w+984*j) (place w)=true) ∧
    Rule30.run (row w a) (start w+984*value w a) (place w)=false := by
  constructor
  · intro j l
    rw [sample w a (Nat.le_of_lt l),decide_eq_true l,Bool.or_true]
  rw [sample w a (Nat.le_refl _),h]
  simp

theorem selected (w : List Nat) (a : Tape) :
    Rule30.run (row w a) (start w+984*value w a) (place w)=(!(a 0)) := by
  rw [sample w a (Nat.le_refl _)]
  simp

theorem pins (w : List Nat) (p : Int) :
    Wire (wire (weights w) p) (fun a=>row w a p) := fixedWire _ _ _ _

theorem outside (w : List Nat) (a : Tape) {p : Int}
    (h : p < -↑(cut (weights w)+radius w:Nat) ∨ 0<p) : row w a p=false :=
  blank _ _ _ _ h

end Timer
end Rule30.Selector.Weighted
