import Rule30.GridRevisitMajorityHigherShift
import Rule30.GridRevisitMajorityHigherShiftPhase
import Rule30.GridRevisitMajorityHigherScanBreak

/-!
The pulse source has one literal cell per weight. The extra fixed
lane starts the first track. The same board admits the moving
transition test at *every* slot up to and including terminal contact.
-/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field
open Twin.Stage
set_option maxHeartbeats 560000
set_option maxRecDepth 2200
set_option Elab.async false

namespace Higher.Shift.Layout
open Field.Crystal
open Lever (weights port beginAt)
open Selector.Weighted (total site)
open Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane
open Lever.Sweep.Patch (Break)

def tag (a : Tape) : Tape
  | 0 => true
  | j+1 => a j

def payload (s : Tape) := Digit.load .low (Shift.load s)
def tape (w : List Nat) (s a : Tape) :=
  Selector.Weighted.seed (weights 1 w) (tag a) (Reset.setup (payload s))
def board (w : List Nat) (s a : Tape) (z : Int) : Row := fun i =>
  Selector.Weighted.board (weights 1 w) (tag a) (payload s) (i-z)
def arm (w : List Nat) (s a : Tape) := steps (tape w s a) (beginAt 1 w)
def contact (w : List Nat) (j : Nat) := beginAt 1 w+Shift.time j
def axis (w : List Nat) (z : Int) (j : Nat) : Int :=
  z+↑(contact w j)-↑(port 1 w+14:Nat)
def pin (w : List Nat) (z : Int) (j : Nat) := z+site (weights 1 w) (j+1)

variable {w : List Nat} {a s : Tape} {j : Nat} {z : Int}

theorem raw (w : List Nat) (s a : Tape) (z : Int) (l : j<w.length) :
    board w s a z (pin w z j)=a j := by
  rw [board,pin,show z+site (weights 1 w) (j+1)-z=site (weights 1 w) (j+1) by omega]
  exact Selector.Weighted.raw _ _ _ (j:=j+1) (by simp [weights,l])

theorem fixed (w : List Nat) (s a b : Tape) (z p : Int)
    (l : ∀j<w.length,p≠pin w z j) : board w s a z p=board w s b z p := by
  have h := Selector.Weighted.wired (weights 1 w) (payload s) (p-z)
  cases e : Selector.Weighted.wire (weights 1 w) (p-z) with
  | none => rw [e] at h;exact h (tag a) (tag b)
  | some j =>
    rw [e] at h
    cases j with
    | zero => exact (h (tag a)).trans (h (tag b)).symm
    | succ j =>
      have d := Selector.Weighted.wire_eq.mp e
      apply False.elim
      apply l j (by simpa [weights] using d.1)
      unfold pin
      omega

theorem single (w : List Nat) (s a : Tape) (z p : Int) (l : j<w.length) (b : Bool) :
    board w s (fun i => if i=j then b else a i) z p =
      if p=pin w z j then b else board w s a z p := by
  have d : tag (fun i => if i=j then b else a i) =
      fun i => if i=j+1 then b else tag a i := by
    funext i
    cases i <;> simp [tag]
  rw [board,d,Selector.Weighted.single _ _ _ (j:=j+1) (by simp [weights,l]),
    board,pin]
  split <;> split <;> first | rfl | omega

theorem east (w : List Nat) (s a : Tape) (z p : Int) (l : z<p) :
    board w s a z p=false := if_pos (by omega : p-z>0)

theorem ready (w : List Nat) (s a : Tape) :
    Ready (arm w s a) (port 1 w) (total w a) s := by
  obtain ⟨h,u⟩ := Selector.Weighted.prepared (weights 1 w) (tag a) (payload s)
  obtain ⟨e,f⟩ := Digit.launch (q:=.low) (i:=total (weights 1 w) (tag a))
    (s:=Shift.load s) (by unfold Selector.Weighted.cut;omega) h u
  have r : total (weights 1 w) (tag a)=4*(2*total w a)+1 := by
    have t : drop (tag a) 1=a := by funext i;rw [drop,Nat.add_comm];rfl
    rw [Lever.weighted,Lever.power,Lever.value,t];rfl
  rw [r,Digit.bit,
    show (4*(2*total w a)+1)/4=2*total w a by omega,
    show decide ((4*(2*total w a)+1)%2=1)=true by simp;omega] at e
  rw [←steps_add] at e f
  exact ⟨by unfold Lever.port;omega,e,f⟩

private theorem shift (x : Row) (z : Int) (t : Nat) (p : Int) :
    Rule30.run (fun i => x (i-z)) t p=Rule30.run x t (p-z) := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih =>
    rw [Rule30.run,Rule30.run,Rule30.step,Rule30.step,ih,ih,ih,
      show p-1-z=p-z-1 by omega,show p+1-z=p-z+1 by omega]

theorem read (w : List Nat) (s a : Tape) (z : Int) (j n : Nat) (p : Int)
    (eq : p=z+↑(contact w j)-↑n) :
    Rule30.run (board w s a z) (contact w j) p=steps (arm w s a) (Shift.time j) n := by
  unfold board
  rw [shift,show p-z=↑(contact w j)-↑n by omega,arm,←steps_add]
  exact Board.tap rfl

theorem issued (w : List Nat) (s a : Tape) (z : Int) (l : j≤total w a) :
    Entry (Rule30.run (board w s a z) (contact w j)) (axis w z j)
      (decide (j<total w a)) (Dial.applyAt source j s) := by
  have h := ready w s a
  have e := h.sample l
  constructor
  · exact (read w s a z j (port 1 w+14) _ rfl).trans e.lead
  · exact (read w s a z j (port 1 w+13) _ (by unfold axis;omega)).trans e.side
  · rw [read w s a z j (port 1 w+12) _ (by unfold axis;omega),
      read w s a z j (port 1 w+11) _ (by unfold axis;omega),e.pair]
  · intro f
    rw [read w s a z j (port 1 w+12) _ (by unfold axis;omega),e.near,f]
    rfl
  funext i
  rw [behind,read w s a z j (port 1 w+15+i) _ (by unfold axis;omega)]
  exact congrFun (h.transfer l) i

theorem sameTest (y : Row) (p : Int) : Break y p ↔ Triple.failed y p := by
  rw [Break,Lever.Sweep.Patch.read,Lever.Sweep.Patch.read,Int.sub_add_cancel]
  rfl

theorem test (w : List Nat) (s a : Tape) (z : Int) (l : j≤total w a) :
    Break (Rule30.run (board w s a z) (contact w j)) (axis w z j+2) ↔ j<total w a :=
  (sameTest _ _).trans ((issued w s a z l).breaks.trans decide_eq_true_iff)

theorem first (w : List Nat) (s a : Tape) (z : Int) :
    Entry (Rule30.run (board w s a z) (contact w 0)) (axis w z 0)
      (decide (0<total w a)) s := issued w s a z (Nat.zero_le _)

theorem size (w : List Nat) :
    contact w 0=1543+360*w.length+768*w.sum ∧
    port 1 w=2223+534*w.length+1216*w.sum := by
  have cost : Selector.Weighted.width (w.map (8 * ·))=232+534*w.length+1216*w.sum ∧
      Selector.Weighted.cost (w.map (8 * ·))=13+30*w.length+64*w.sum := by
    induction w with
    | nil => exact ⟨rfl,rfl⟩
    | cons m w ih =>
      rw [List.map_cons,Selector.Weighted.width,Selector.Weighted.cost,ih.1,ih.2,
        List.length_cons,List.sum_cons,Selector.Weighted.lane,Selector.Weighted.wait]
      omega
  unfold contact Shift.time Lever.port Lever.beginAt Selector.Weighted.cut Selector.Weighted.ticks
    Selector.Weighted.ray Selector.Weighted.date Selector.Weighted.base weights
  rw [Selector.Weighted.width,Selector.Weighted.cost,show 4*2^1=8 from rfl,
    cost.1,cost.2,Selector.Weighted.lane,Selector.Weighted.wait]
  omega

end Higher.Shift.Layout

end Rule30.Grid.Revisit.Majority
