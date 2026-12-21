import Rule30.GridRevisitMajoritySignedZeroLayout
import Rule30.GridRevisitMajorityHigherShiftPhase

/-!
An arbitrary legal signed script produces one physical comparison.
The comparison controls a following program of Boolean and subtraction
operations. The same orbit has later pulse slots for all higher digits,
and a fixed marker theorem for every ordinary tick including startup.
-/
namespace Rule30.Grid.Revisit.Majority.Signed.Zero.Receiver
open RingScan (Tape)
open Higher.Shift (stage phase even Motion)
open Higher.Triple (failed)
open Rule30.Grid.Revisit.PhaseCounter hiding value read
open LampStop.Borrow
open LampStop.Borrow.Script (Job code ticks)
open HiddenTile.Register (detector)
open HiddenTile.Relay (put)
set_option Elab.async false
set_option maxHeartbeats 1300000

def beginAt (p : List Signed.Op) (r : Nat) := Signed.Script.date p.length+(1+r)
def deadline (p : List Signed.Op) (r : Nat) (v : List Job) := beginAt p r+(ticks v+1)
def date (p : List Signed.Op) (r : Nat) (v : List Job) := Dock.date (deadline p r v)
def target (p : List Signed.Op) (r : Nat) (v : List Job) :=
  Dock.port (deadline p r v)+↑(ticks v)
def location (p : List Signed.Op) (r : Nat) (v : List Job) := target p r v+↑r
def origin (p : List Signed.Op) (r : Nat) (v : List Job) := location p r v-1
def stream (p : List Signed.Op) (r : Nat) (v : List Job) :=
  Landing.wire (deadline p r v) (code v)
def board (p : List Signed.Op) (r : Nat) (v : List Job) (u : Input) :=
  Layout.board p u (stage r (stream p r v)) (location p r v)
def start (p : List Signed.Op) (r : Nat) (v : List Job) (u : Input) :=
  run (board p r v u) (Signed.Script.date p.length)
def test (p : List Signed.Op) (u : Input) := decide (0<Layout.total p u)
def result (p : List Signed.Op) (r : Nat) (v : List Job) (u : Input) :=
  LampStop.Borrow.Script.value (phase (test p u) r) v

variable {p : List Signed.Op} {u : Input} {r : Nat} {v : List Job}
variable {x : Row} {q : Int} {b : Bool} {d : Nat}

private theorem align (g : Motion x q b r (Landing.wire d (code v))) (e : x q=false) :
    Landing.Plan (run x r) (q-↑r) (phase b r) v d :=
  g.plan (fun _ => e)

theorem entry (h : Safe p u 0) (r : Nat) (v : List Job) :
    Contact (start p r v u) (origin p r v) (test p u) (stage r (stream p r v)) :=
  Layout.first h _ _

theorem pulse (h : Safe p u 0) (r : Nat) (v : List Job) :
    let y := run (board p r v u) (Signed.Script.date p.length+1)
    let q := origin p r v
    (failed (start p r v u) (q+2) ↔ 0<Layout.total p u) ∧
      (y (q+1),y (q+2))=(false,test p u) := by
  have e := entry h r v
  dsimp only
  rw [run_add]
  exact ⟨e.breaks.trans decide_eq_true_iff,e.pulse⟩

theorem position (p : List Signed.Op) (r : Nat) (v : List Job) :
    origin p r v+1-↑r=target p r v := by unfold origin location;omega

theorem program (h : Safe p u 0) (r : Nat) (v : List Job) :
    Landing.Plan (run (board p r v u) (beginAt p r)) (target p r v)
      (phase (test p u) r) v (deadline p r v) := by
  have e := entry h r v
  rw [beginAt,run_add,run_add,←position]
  exact align e.motion (congrArg Prod.fst e.pulse)

theorem arithmetic (h : Safe p u 0) (r : Nat) (a v : List Job) (bits : List Bool) :
    let jobs := a++.sub bits::v
    Written (run (board p r jobs u) (beginAt p r+ticks a)) (target p r jobs-↑(ticks a))
      3 1 (LampStop.Borrow.Script.value (phase (test p u) r) a) bits := by
  dsimp only
  rw [run_add]
  exact LampStop.Borrow.Script.at_sub (u:=a) (v:=v) (program h r _).regular

theorem reached (h : Safe p u 0) (r : Nat) (v : List Job) :
    Landing.Boundary (board p r v u) (deadline p r v) (deadline p r v) (result p r v u) := by
  have e := (program h r v).reached rfl
  constructor
  · intro i l
    rw [show deadline p r v=beginAt p r+(ticks v+1) from rfl,run_add]
    exact e.west i l
  rw [show deadline p r v=beginAt p r+(ticks v+1) from rfl,run_add]
  exact e.control

theorem alarm (h : Safe p u 0) (r : Nat) (v : List Job) (t : Nat) :
    detector.fires (run (board p r v u) t) ↔ t=date p r v ∧ result p r v u=true :=
  (reached h r v).detect (k:=0) rfl t

theorem stationary (h : Safe p u 0) (e : r%2=0) (t : Nat) :
    detector.fires (run (board p r [] u) t) ↔ t=date p r [] ∧ 0<Layout.total p u := by
  rw [alarm h,result,Higher.Shift.even _ e,LampStop.Borrow.Script.value,test,decide_eq_true_iff]

theorem west (h : Safe p u 0) (r : Nat) (v : List Job) :
    HiddenTile.Restart.Past (board p r v u)
      (Landing.limit (deadline p r v) (deadline p r v)) :=
  (reached h r v).past

theorem east (p : List Signed.Op) (r : Nat) (v : List Job) (u : Input) (i : Int)
    (e : location p r v+↑(Signed.Script.center p.length)<i) :
    board p r v u i=false := Layout.east _ _ _ _ _ e

theorem raw (p : List Signed.Op) (r : Nat) (v : List Job) (u : Input) (j : Fin p.length) :
    board p r v u (Layout.pin p (location p r v) j)=u j := Layout.input _ _ _ _ _

theorem fixed (p : List Signed.Op) (r : Nat) (v : List Job) (u a : Input) (i : Int)
    (e : ∀j,i≠Layout.pin p (location p r v) j) :
    board p r v u i=board p r v a i := Layout.fixed _ _ _ _ _ _ e

theorem single (p : List Signed.Op) (r : Nat) (v : List Job) (u : Input) (j : Fin p.length)
    (c : Bool) (i : Int) :
    board p r v (fun k => if k=j.val then c else u k) i=
      if i=Layout.pin p (location p r v) j then c else board p r v u i :=
  Layout.one _ _ _ _ _ _ _

theorem replace (h : Safe p u 0) (r : Nat) (v : List Job) (c : Bool) (s : Nat) :
    let y := run (board p r v u) (Signed.Script.date p.length+1)
    let q := origin p r v+2
    y q=test p u ∧
    (detector.fires (run (put y q c) s) ↔
      s+(Signed.Script.date p.length+1)=date p r v ∧
      LampStop.Borrow.Script.value (phase c r) v=true) := by
  have g := entry h r v
  have e : put (run (start p r v u) 1) (origin p r v+2) c (origin p r v+1)=false := by
    rw [put,if_neg (by omega)]
    exact congrArg Prod.fst g.pulse
  have a := (align (g.replace c) e).reached (position p r v)
  let y := put (run (start p r v u) 1) (origin p r v+2) c
  have z : Landing.Boundary y (deadline p r v) (r+(ticks v+1))
      (LampStop.Borrow.Script.value (phase c r) v) := by
    constructor
    · intro i l
      rw [run_add];exact a.west i l
    rw [run_add];exact a.control
  dsimp only
  rw [run_add]
  exact ⟨congrArg Prod.snd g.pulse,
    z.detect (k:=Signed.Script.date p.length+1) (by unfold deadline beginAt;omega) s⟩

theorem erase (h : Safe p u 0) (e : r%2=0) (a : 0<Layout.total p u) (s : Nat) :
    let y := run (board p r [] u) (Signed.Script.date p.length+1)
    let q := origin p r []+2
    y q=true ∧ ¬detector.fires (run (put y q false) s) := by
  have g := replace h r [] false s
  rw [Higher.Shift.even _ e,LampStop.Borrow.Script.value,test,decide_eq_true a] at g
  exact ⟨g.1,fun z => Bool.noConfusion (g.2.mp z).2⟩

theorem terminal (h : Safe p u 0) (l : 3≤r) (v : List Job) (c : Bool) :
    let i := Layout.slots p u
    let q := Layout.site (location p r v) i
    let y := run (board p r v u) (Layout.tick p i+1)
    (y (q+1),y (q+2))=(false,Layout.flag p u) ∧
      Gate y q (Layout.flag p u) (digit i) (digit (i/2)) ∧
      Gate (put y (q+2) c) q c (digit i) (digit (i/2)) := by
  dsimp only
  rw [run_add]
  exact Layout.terminal h _ l c

end Rule30.Grid.Revisit.Majority.Signed.Zero.Receiver
