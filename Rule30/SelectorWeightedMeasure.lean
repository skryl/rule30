import Rule30.SelectorWeightedPhysical
import Rule30.GridRevisitVisitQuadPulseBeatMeetEchoOrbit

/-!
A single positive literal pays 504 ordinary pulses when high, 560
when low. An extra bank of four credits makes the common charge a
multiple of 56. Count the initial clock itself as part of the data.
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

namespace Measure
open Quad.Pulse.Beat.Toggle (Shows trit)
open Field.Saturate
variable {v : List Bool}

def stage (b : Bool) (s : Tape) :=
  fast true (bank 4 (fast (!b) (bank 56 s)))

theorem bill (hn : 2≤n) (h : Running x n i c) (p : drop x n=stage b s) :
    Running x (n+9476) (i+504+56*(!b).toNat) b ∧ drop x (n+9476)=s := by
  unfold stage at p
  obtain ⟨f,d⟩ := run_fast hn h p
  rw [show (!c && !true)=(!true) by cases c <;> rfl] at f
  obtain ⟨g,u⟩ := credit (by omega) f d
  obtain ⟨k,q⟩ := run_fast (by omega) g u
  rw [show (!(!true) && !(!b))=(!(!b)) by cases b <;> rfl] at k
  have z := credit (by omega) k q
  rw [Bool.not_not,show n+178+152*4+178+152*56=n+9476 by omega,
    show i+10+8*4+4*true.toNat+10+8*56+56*(!b).toNat=i+504+56*(!b).toNat by
      simp <;> omega] at z
  exact z

def bundle : List Bool → Tape → Tape
  | [],s => slow false (bank 2 s)
  | b::v,s => stage b (bundle v s)

def units (v : List Bool) := 1+9*v.length+v.count false
def span (k : Nat) := 536+9476*k
def charge (v : List Bool) := 29+504*v.length+56*v.count false

theorem train (hn : 2≤n) (h : Running x n i c) (p : drop x n=bundle v s) :
    Running x (n+span v.length) (i+charge v) true ∧ drop x (n+span v.length)=s := by
  induction v generalizing n i c with
  | nil =>
    rw [bundle] at p
    obtain ⟨f,d⟩ := run_slow hn h p
    rw [show (c || !false)=(!false) by cases c <;> rfl] at f
    have z := credit (by omega) f d
    rw [show n+232+152*2=n+span [].length by unfold span;simp <;> omega,
      show i+13+8*2+2*false.toNat=i+charge [] by unfold charge;simp <;> omega] at z
    exact z
  | cons b v ih =>
    rw [bundle] at p
    obtain ⟨f,d⟩ := bill hn h p
    have z := ih (by omega) f d
    rw [show n+9476+span v.length=n+span (b::v).length by
          rw [List.length_cons];unfold span;omega,
        show i+504+56*(!b).toNat+charge v=i+charge (b::v) by
          cases b <;> simp [charge] <;> omega] at z
    exact z

def length (k : Nat) := 1058+9476*k
def stock (v : List Bool) (s : Tape) := pad (bundle v (prefixTape Reset.route s))

theorem incoming (v : List Bool) (s : Tape) :
    Future (stock v s) (length v.length) ((stack (1+56*units v)).reverse++fence) ∧
    drop (stock v s) (length v.length)=s := by
  let n := 168+span v.length
  let i := 8+charge v
  obtain ⟨f,p⟩ := init (bundle v (prefixTape Reset.route s))
  obtain ⟨h,d⟩ := train (by decide) f p
  change Running (stock v s) n i true at h
  change drop (stock v s) n=prefixTape Reset.route s at d
  have t : drop (steps (stock v s) (12*i)) n=
      prefixTape Reset.route (fillTrace (stack i) s) := by
    rw [Repeat.before,show trace _ _ _=_ from h.pulses,d]
    exact shiftStock _ _ _
  obtain ⟨g,y⟩ := packet (Reset.recode true) (by unfold n;omega) h.mark t
  have z : Distance (stock v s) (n+Field.width Reset.route) (20+i) := by
    rw [Distance,Nat.add_comm 20 i,Nat.mul_add,steps_add,Nat.add_comm (12*i),
      Profile.join,reverse_cancel,show trace _ _ _=_ from g,Field.across h.pulses t,
      Nat.add_comm i 20,append_train history 20 i]
  rw [show length v.length=n+Field.width Reset.route by
    rw [show Field.width Reset.route=354 by rfl];unfold n length span;omega,
    show 1+56*units v=20+i by unfold i units charge;omega]
  refine ⟨z.future.join ?_,Field.endStock (w:=Reset.route) d⟩
  rw [List.length_reverse,stack,Field.train_size,Nat.add_comm 20 i,Nat.mul_add,steps_add]
  exact y.future

end Measure
end Rule30.Selector.Weighted
