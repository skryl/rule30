import Rule30.GridRevisitMajorityHigherShiftBoard
import Rule30.GridRevisitMajorityHigherShiftReset

/-!
A failed local transition selects subsequent arithmetic and a
stationary receiver on the same ordinary orbit. No count or probe
result is used to prepare either the track or the program. The detector
theorem quantifies over all ordinary times, including startup.
-/
namespace Rule30.Grid.Revisit.Majority.Higher.Shift.Receiver
open RingScan (Tape)
open Rule30.Selector.Weighted (total)
open Grid.Revisit.PhaseCounter hiding value read
open LampStop.Borrow
open LampStop.Borrow.Script (Job code ticks value)
open HiddenTile.Register (detector)
open Lever.Sweep.Patch (Break read)
open HiddenTile.Relay (put)
set_option Elab.async false
set_option maxHeartbeats 1000000

def beginAt (w : List Nat) (r : Nat) := Layout.contact w 0 + (1+r)
def deadline (w : List Nat) (r : Nat) (v : List Job) := beginAt w r + (ticks v+1)
def date (w : List Nat) (r : Nat) (v : List Job) := Dock.date (deadline w r v)
def target (w : List Nat) (r : Nat) (v : List Job) := Dock.port (deadline w r v)+↑(ticks v)
def offset (w : List Nat) (r : Nat) (v : List Job) :=
  target w r v + ↑r - 1 - Layout.axis w 0 0
def site (w : List Nat) (r : Nat) (v : List Job) := Layout.axis w (offset w r v) 0
def stream (w : List Nat) (r : Nat) (v : List Job) :=
  Landing.wire (deadline w r v) (code v)
def board (w : List Nat) (r : Nat) (v : List Job) (a : Tape) :=
  Layout.board w (stage r (stream w r v)) a (offset w r v)
def start (w : List Nat) (r : Nat) (v : List Job) (a : Tape) :=
  run (board w r v a) (Layout.contact w 0)
def input (w : List Nat) (a : Tape) := decide (0<total w a)
def result (w : List Nat) (r : Nat) (v : List Job) (a : Tape) :=
  value (phase (input w a) r) v

variable (w : List Nat) (r : Nat) (v : List Job) (a : Tape)

theorem position : site w r v+1-↑r=target w r v := by
  unfold site offset Layout.axis
  omega

theorem issued : Entry (start w r v a) (site w r v) (input w a) (stage r (stream w r v)) :=
  Layout.first _ _ _ _

theorem breaks : Break (start w r v a) (site w r v+2) ↔ 0<total w a :=
  (Layout.sameTest _ _).trans ((issued w r v a).breaks.trans decide_eq_true_iff)

theorem track {t : Nat} (l : t<r) :
    ¬Break (run (board w r v a) (beginAt w t)) (site w r v+1-↑t) := by
  rw [beginAt,run_add,run_add,Layout.sameTest]
  exact (issued w r v a).motion.normal l

theorem phaseAt {t : Nat} (l : 0<t) (e : t≤r) :
    read (run (board w r v a) (beginAt w t)) (site w r v+1-↑t) =
      (false,phase (input w a) t) := by
  rw [beginAt,run_add,run_add]
  exact (issued w r v a).motion.output l e

theorem program (l : 0<r) :
    Landing.Plan (run (board w r v a) (beginAt w r)) (target w r v)
      (phase (input w a) r) v (deadline w r v) := by
  rw [beginAt,run_add,←position]
  exact (issued w r v a).plan l

theorem launched (l : 0<r) :
    Landing.Boundary (board w r v a) (deadline w r v) (deadline w r v) (result w r v a) := by
  have h := (program w r v a l).reached rfl
  refine ⟨fun i e => ?_,?_⟩
  · rw [show deadline w r v=beginAt w r+(ticks v+1) from rfl,run_add]
    exact h.west i e
  rw [show deadline w r v=beginAt w r+(ticks v+1) from rfl,run_add]
  exact h.control

theorem alarm (l : 0<r) (s : Nat) :
    detector.fires (run (board w r v a) s) ↔ s=date w r v ∧ result w r v a=true :=
  (launched w r v a l).detect (k:=0) rfl s

theorem ever (l : 0<r) :
    detector.eventually (board w r v a) ↔ result w r v a=true :=
  ⟨fun ⟨s,h⟩ => ((alarm w r v a l s).mp h).2,
    fun h => ⟨_,(alarm w r v a l _).mpr ⟨rfl,h⟩⟩⟩

theorem stationary (l : 0<r) (e : r%2=0) (s : Nat) :
    detector.fires (run (board w r [] a) s) ↔
      s=date w r [] ∧ Break (start w r [] a) (site w r []+2) := by
  rw [alarm _ _ _ _ l,breaks,result,even _ e,value,input,decide_eq_true_iff]

theorem arithmetic (l : 0<r) (u : List Job) (bits : List Bool) :
    let jobs := u++.sub bits::v
    Written (run (board w r jobs a) (beginAt w r+ticks u)) (target w r jobs-↑(ticks u))
      3 1 (value (phase (input w a) r) u) bits := by
  dsimp only
  rw [run_add]
  exact Script.at_sub (u:=u) (v:=v) (program w r _ a l).regular

theorem west (l : 0<r) :
    HiddenTile.Restart.Past (board w r v a) (Landing.limit (deadline w r v) (deadline w r v)) :=
  (launched w r v a l).past

theorem east (p : Int) (l : offset w r v<p) : board w r v a p=false :=
  Layout.east _ _ _ _ _ l

theorem raw {j : Nat} (l : j<w.length) :
    board w r v a (Layout.pin w (offset w r v) j)=a j := Layout.raw _ _ _ _ l

theorem fixed (b : Tape) (p : Int) (l : ∀j<w.length,p≠Layout.pin w (offset w r v) j) :
    board w r v a p=board w r v b p := Layout.fixed _ _ _ _ _ _ l

theorem single {j : Nat} (l : j<w.length) (b : Bool) (p : Int) :
    board w r v (fun i => if i=j then b else a i) p =
      if p=Layout.pin w (offset w r v) j then b else board w r v a p :=
  Layout.single _ _ _ _ _ l b

theorem repair (l : 0<r) (s : Nat) :
    let x := start w r v a
    let p := site w r v+1
    x p=(!input w a) ∧
    (detector.fires (run (put x p true) s) ↔
      s+Layout.contact w 0=date w r v ∧ value (phase false r) v=true) := by
  refine ⟨(issued w r v a).side,?_⟩
  have h := ((issued w r v a).repair.plan l).reached (position w r v)
  let y := put (start w r v a) (site w r v+1) true
  have z : Landing.Boundary y (deadline w r v) (1+r+(ticks v+1)) (value (phase false r) v) := by
    refine ⟨fun i e => ?_,?_⟩
    · rw [run_add];exact h.west i e
    rw [run_add];exact h.control
  exact z.detect (k:=Layout.contact w 0) (by unfold deadline beginAt;omega) s

theorem erase (l : 0<r) (e : r%2=0) (h : 0<total w a) (s : Nat) :
    let x := start w r [] a
    let p := site w r []+1
    x p=false ∧ Break x (p+1) ∧ ¬Break (put x p true) (p+1) ∧
      ¬detector.fires (run (put x p true) s) := by
  have q := repair w r [] a l s
  dsimp only
  rw [show site w r []+1+1=site w r []+2 by omega]
  rw [even _ e,Script.value,input,decide_eq_true h] at q
  exact ⟨q.1,(breaks w r [] a).mpr h,
    fun z => Bool.noConfusion ((issued w r [] a).repair.breaks.mp ((Layout.sameTest _ _).mp z)),
    fun z => Bool.noConfusion (q.2.mp z).2⟩

private theorem emitted {x : Row} {p : Int} {b : Bool} {v : Tape} (e : Entry x p b v) :
    read (run x 1) (p+1)=(b,b) := by
  rw [Lever.Sweep.Patch.read,show p+1+1=p+2 by omega]
  exact e.pulse

/-- Replace exactly the emitted pair, after the transition has occurred. -/
theorem replacePair (l : 0<r) (c d : Bool) (s : Nat) :
    let y := run (board w r v a) (Layout.contact w 0+1)
    let p := site w r v+1
    read y p=(input w a,input w a) ∧
    (detector.fires (run (changePair y p c d) s) ↔
      s+(Layout.contact w 0+1)=date w r v ∧ value (phase (c || d) r) v=true) := by
  dsimp only
  rw [run_add]
  have e := issued w r v a
  refine ⟨?_,?_⟩
  · exact emitted e
  have h := ((e.motion.replace c d).plan (by omega)).reached (position w r v)
  let y := changePair (run (start w r v a) 1) (site w r v+1) c d
  have z : Landing.Boundary y (deadline w r v) (r+(ticks v+1)) (value (phase (c || d) r) v) := by
    refine ⟨fun i g => ?_,?_⟩
    · rw [run_add];exact h.west i g
    rw [run_add];exact h.control
  exact z.detect (k:=Layout.contact w 0+1) (by unfold deadline beginAt;omega) s

theorem reset (l : 0<r) (e : r%2=0) (h : 0<total w a) (s : Nat) :
    let y := run (board w r [] a) (Layout.contact w 0+1)
    let p := site w r []+1
    read y p=(true,true) ∧ ¬detector.fires (run (changePair y p false false) s) := by
  have q := replacePair w r [] a l false false s
  rw [even _ e,Script.value,input,decide_eq_true h] at q
  exact ⟨q.1,fun f => Bool.noConfusion (q.2.mp f).2⟩

end Rule30.Grid.Revisit.Majority.Higher.Shift.Receiver
