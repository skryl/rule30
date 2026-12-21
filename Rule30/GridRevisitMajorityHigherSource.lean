import Rule30.GridRevisitMajorityHigherWrite
import Rule30.GridRevisitMajorityHigherBoard

/-!
The first bare input chooses the final mark. The remaining inputs generate a weighted count at the selected power of two. No value-dependent precomputation is used to choose the clock or the receiving contact.
-/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field
open Twin.Stage
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
set_option Elab.async false

namespace Higher.Lever
open Field.Crystal
open Rule30.Selector.Weighted (total seed ticks cut site wire)
open Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane

def weights (k : Nat) (w : List Nat) := 1 :: w.map (4*2^k * ·)
def value (w : List Nat) (a : Tape) := total w (drop a 1)
def setup := Digit.load .low (load empty)
def reference (k : Nat) (w : List Nat) (a : Tape) := seed (weights k w) a (Reset.setup setup)
def port (k : Nat) (w : List Nat) := cut (weights k w)+783
def beginAt (k : Nat) (w : List Nat) := ticks (weights k w)+498
def date (k : Nat) (w : List Nat) (a : Tape) := beginAt k w+epoch k (value w a)

theorem weighted (k : Nat) (w : List Nat) (a : Tape) :
    total (weights k w) a=4*power k (value w a)+(a 0).toNat := by
  have s (l : List Nat) (c : Tape) :
      total (l.map (4*2^k * ·)) c=4*2^k*total l c := by
    induction l generalizing c with
    | nil => simp [Selector.Weighted.total]
    | cons m l ih =>
      rw [List.map_cons,Selector.Weighted.total,Selector.Weighted.total,ih,Nat.mul_add,Nat.mul_assoc (4*2^k) m]
  rw [weights,Selector.Weighted.total,s,value,power,Nat.one_mul,Nat.mul_assoc 4,Nat.add_comm]

theorem start (k : Nat) (w : List Nat) (a : Tape) :
    Contact (steps (reference k w a) (date k w a)) (port k w) (index k) (a 0)
      (odd (value w a)) (correction k (value w a)) := by
  obtain ⟨h,u⟩ := Selector.Weighted.prepared (weights k w) a setup
  obtain ⟨e,d⟩ := Digit.launch (q:=.low) (i:=total (weights k w) a) (s:=load empty)
    (by unfold Selector.Weighted.cut;omega) h u
  rw [weighted,Digit.bit,show (4*power k (value w a)+(a 0).toNat)/4=power k (value w a)
    by cases a 0 <;> simp <;> omega,
    show decide ((4*power k (value w a)+(a 0).toNat)%2=1)=a 0 by
      cases a 0 <;> simp <;> omega] at e
  have z := openRun (by unfold Selector.Weighted.cut;omega) e d (show Blank empty k from fun _ _ => rfl)
  rw [←steps_add,←steps_add,←Nat.add_assoc,stored,show empty (index k+1)=false from rfl,Bool.xor_false] at z
  exact z

def endRay (k : Nat) (w : List Nat) := ray (port k w) (index k)+1
def sheet (k : Nat) (w : List Nat) (a : Tape) (v : Bool) : Tape := fun j =>
  if j<endRay k w then reference k w a j else if j=endRay k w then v else false
def board (k : Nat) (w : List Nat) (a : Tape) (v : Bool) := RingScan.row (sheet k w a v)
def polarity (k : Nat) (w : List Nat) := reference k w empty (endRay k w)
def data (k : Nat) (w : List Nat) (a : Tape) (v : Bool) :=
  correction k (value w a) ^^ (polarity k w ^^ v)

theorem fixed (k : Nat) (w : List Nat) (a : Tape) :
    reference k w a (endRay k w)=polarity k w := by
  have z : wire (weights k w) (-↑(endRay k w))=none := by
    cases g : wire (weights k w) (-↑(endRay k w)) with
    | none => rfl
    | some j =>
      obtain ⟨l,q⟩ := Selector.Weighted.wire_eq.mp g
      have r := (Selector.Weighted.contained _ l).1
      unfold endRay ray port at q
      omega
  have t := Selector.Weighted.wired (weights k w) setup (-↑(endRay k w))
  rw [z,Selector.Wire] at t
  simpa [Selector.Weighted.board,RingScan.row,reference,polarity] using t a empty

theorem stay {x y : Tape} {n : Nat} (h : ∀j<n,x j=y j) (t : Nat) :
    (steps x t n ^^ steps y t n)=(x n ^^ y n) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [steps,steps,←ih]
    have p := Machine.Fixed.tickSame h t
    have u : ∀ a b c : Bool, ((a ^^ c) ^^ (b ^^ c))=(a ^^ b) := by decide
    match n with
    | 0 => rfl
    | 1 => rw [push,push,p 0 (by omega),u]
    | j+2 => rw [push,push,p j (by omega),p (j+1) (by omega),u]

theorem arrive (k : Nat) (w : List Nat) (a : Tape) (v : Bool) :
    Contact (steps (sheet k w a v) (date k w a)) (port k w) (index k) (a 0)
      (odd (value w a)) (data k w a v) := by
  have h := start k w a
  have p : ∀j<endRay k w,reference k w a j=sheet k w a v j := fun _ l => (if_pos l).symm
  have g := Machine.Fixed.tickSame p (date k w a)
  have z := stay p (date k w a)
  rw [fixed,show sheet k w a v (endRay k w)=v by simp [sheet]] at z
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact (g _ (by unfold endRay ray;omega)).symm.trans h.edge
  · exact (g _ (by unfold endRay ray;omega)).symm.trans h.mark
  · intro l hl
    exact (g _ (by unfold endRay ray;omega)).symm.trans (h.clear l hl)
  · exact (g _ (by unfold endRay;omega)).symm.trans h.high
  unfold endRay at z
  rw [h.data] at z
  exact (by decide : ∀ x y d : Bool,(x ^^ y)=d → y=(x ^^ d)) _ _ _ z

end Higher.Lever

end Rule30.Grid.Revisit.Majority
