import Rule30.GridRevisitMajorityHigherShiftSweep
import Rule30.GridRevisitMajorityHigherTripleGuard
import Rule30.SelectorWeightedTimer

/-!
The early branch goes to the alarm. A second, distinct branch is
issued by the first changed dyadic pin at the end of the pulse
train. Its arithmetic uses two more memory cells on the same orbit.
-/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field
open Twin.Stage
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
set_option Elab.async false

namespace Higher.Shift.Orbit
open Field.Crystal
open Lever (power)
open Sweep (index)
open Selector.Weighted (total)
open LampStop.Borrow.Script (Job)
open HiddenTile.Register (detector)

def radius (w : List Nat) := 96*(w.sum+1)
def arrival (w : List Nat) (a : Tape) := Layout.contact w (total w a)
def entry (w : List Nat) (a : Tape) (z : Int) := Layout.axis w z (total w a)
def issued (w : List Nat) (a : Tape) (r : Nat) (f : Diagonal.Tape) (z : Int) :=
  Rule30.run (Layout.board w (stage r f) a z) (arrival w a)
def data (w : List Nat) (a : Tape) := Dial.cell source (total w a)
def later (w : List Nat) (a : Tape) (v : List Job) :=
  Rule30.run (Receiver.board w (radius w) v a) (arrival w a)
def position (w : List Nat) (a : Tape) (v : List Job) := entry w a (Receiver.offset w (radius w) v)

variable {w : List Nat} {a : Tape} {r k m : Nat} {f : Diagonal.Tape} {z : Int}

theorem positive (w : List Nat) : 0<radius w := by unfold radius;omega

theorem room (h : total w a=power k (2*m+1)) : index k+3<2*radius w := by
  have u := Dial.bound source k
  rw [Dial.edge,show source.word.length=96 from rfl] at u
  have b := Selector.Weighted.Timer.limited w a
  rw [h,power,Nat.mul_succ] at b
  unfold index radius
  omega

theorem ready (w : List Nat) (a : Tape) (r : Nat) (f : Diagonal.Tape) (z : Int) :
    Entry (issued w a r f z) (entry w a z) false (Dial.applyAt source (total w a) (stage r f)) := by
  have t := Layout.issued w (stage r f) a z (Nat.le_refl _)
  rw [decide_eq_false (Nat.lt_irrefl _)] at t
  exact t

theorem guard (w : List Nat) (a : Tape) (r : Nat) (f : Diagonal.Tape) (z : Int) :
    (issued w a r f z (entry w a z+4) || issued w a r f z (entry w a z+5))=false := by
  have q := Layout.ready w (stage r f) a
  have t : Window (Layout.arm w (stage r f) a) (Lever.port 1 w) 13 Lever.word.testBit := by
    intro i h
    rw [q.panel.head _ (by omega),←show Shift.word%2^13=Lever.word from rfl,
      Nat.testBit_mod_two_pow]
    simp [h]
  have g := Lever.guard q.floor q.active t
  rw [show 48*(2*total w a)+(104+Bool.toNat true)=Shift.time (total w a) by
    unfold Shift.time;rw [show Bool.toNat true=1 from rfl];omega] at g
  rw [issued,arrival,Layout.read w _ a z _ (Lever.port 1 w+10) _ (by unfold entry Layout.axis;omega),
    Layout.read w _ a z _ (Lever.port 1 w+9) _ (by unfold entry Layout.axis;omega),g.1,g.2]
  rfl

theorem last (w : List Nat) (a : Tape) (v : List Job) :
    Sweep.Last (later w a v) (position w a v) (radius w) (total w a) :=
  Sweep.finish (ready _ _ _ _ _)

theorem track (h : total w a=power k (2*m+1)) (f : Diagonal.Tape) (z : Int) :
    Triple.Track (issued w a (radius w) f z) (entry w a z) (index k) true true
      (data w a (index k+1)) (data w a (index k+2)) := by
  have g := ready w a (radius w) f z
  have d := (Sweep.finish g).data
  have e := room h
  refine ⟨g.lead,g.side,g.pair,fun i u=>(d i (by omega)).trans ?_,(d _ (by omega)).trans ?_,?_,?_⟩
  · rw [h]
    exact Sweep.quiet _ _ u
  · rw [h]
    exact Sweep.high _ _
  · have q := d (index k+1) (by omega)
    rw [behind,show entry w a z-1-↑(index k+1:Nat)=entry w a z-2-↑(index k) by omega] at q
    exact q
  have q := d (index k+2) (by omega)
  rw [behind,show entry w a z-1-↑(index k+2:Nat)=entry w a z-3-↑(index k) by omega] at q
  exact q

theorem orbit (h : total w a=power k (2*m+1)) (v : List Job) (t : Nat) :
    let x := later w a v
    let p := position w a v
    let j := index k
    let s := Triple.site p j
    let c := Triple.odd (j/2)
    let b := Triple.odd j
    (detector.fires (Rule30.run (Receiver.board w (radius w) v a) t) ↔
      t=Receiver.date w (radius w) v ∧ Receiver.result w (radius w) v a=true) ∧
    (∀i<j/2,¬Sweep.broken x p i) ∧ Sweep.broken x p (j/2) ∧
    Rule30.run x (j/2+2) s=Triple.signal b c true ∧
    Rule30.run x (j/2+3) (s+1)=(!Triple.signal b c true) ∧
    Rule30.run x (j/2+4) s=Triple.arithmetic b c true (data w a (j+1)) (data w a (j+2)) := by
  have g := last w a v
  rw [h] at g
  have b := g.interrupt (by have := room h;omega)
  exact ⟨Receiver.alarm _ _ _ _ (positive _) t,b.1,b.2,
    (track h (Receiver.stream w (radius w) v) (Receiver.offset w (radius w) v)).branch
      (fun _ => guard _ _ _ _ _)⟩

theorem restore (h : total w a=power k (2*m+1)) (v : List Job) :
    let x := later w a v
    let p := position w a v
    let j := index k
    let s := Triple.site p j
    let y := Rule30.run x (j/2+2)
    let b := Triple.signal (Triple.odd j) (Triple.odd (j/2)) false
    y s=(!b) ∧ Rule30.step (Triple.put y s b) (s+1)=(!Rule30.run x (j/2+3) (s+1)) ∧
      Rule30.run (Triple.put y s b) 2 s=(!Rule30.run x (j/2+4) s) :=
  (track h (Receiver.stream w (radius w) v) (Receiver.offset w (radius w) v)).restore
    (fun _=>guard _ _ _ _ _)

theorem compare (w : List Nat) (a b : Tape) (u v : List Job) (l : index k≤2*radius w) :
    (∀j<k,Sweep.write (later w a u) (position w a u) (index j)=
      Sweep.write (later w b v) (position w b v) (index j)) ↔ total w a%2^k=total w b%2^k :=
  (last w a u).read (last w b v) l

end Higher.Shift.Orbit

end Rule30.Grid.Revisit.Majority
