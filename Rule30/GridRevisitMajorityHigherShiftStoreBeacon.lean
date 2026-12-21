import Rule30.GridRevisitMajorityHigherShiftStoreSeries
import Rule30.GridRevisitMajorityHigherShiftWordDock

/-!
The finite chain can release its last result to the fixed alarm.
The input phase is shared by the two possible alarm outcomes.
In a separate diagnostic run change one physical operand at any
two-bit stage, leaving the subsequent program and detector intact.
-/
namespace Rule30.Grid.Revisit.Majority.Higher.Shift.Store.Fan.Beacon
open LampStop.Borrow.Landing (Boundary Plan wire limit)
open LampStop.Borrow.Script (Job code ticks value)
open Word (Line duration emits Route)
open Rule30.Grid.Revisit.PhaseCounter.Dock (port date)
open HiddenTile.Register (detector)
open HiddenTile.Restart (Past)
set_option maxHeartbeats 1700000
set_option maxRecDepth 5000
set_option Elab.async false

def deadline (s : Nat) (a : List Step) (v : List Job) := s+cost a+(ticks v+1)
def receiver (s : Nat) (a : List Step) (v : List Job) := Rule30.Grid.Revisit.PhaseCounter.Dock.date (deadline s a v)
def atSite (s : Nat) (a : List Step) (v : List Job) :=
  port (deadline s a v)+↑(ticks v)+↑(travel a)
def plan (s : Nat) (a : List Step) (v : List Job) :=
  series a (wire (deadline s a v) (code v))
def Ready (x : Row) (s : Nat) (b : Bool) (a : List Step) (v : List Job) :=
  Line (run x s) (atSite s a v) (false,b) (plan s a v)

variable {x : Row} {s t r : Nat} {b : Bool} {F : Device} {a c : List Step}
  {k : Function} {q v : List Job}

theorem reached (h : Ready x s b a v) :
    Boundary x (deadline s a v) (deadline s a v) (value (eval a b) v) := by
  have u := perform h
  rw [←run_add,atSite,Int.add_sub_cancel] at u
  exact Word.before ((Word.plan u).reached rfl)

theorem detect (h : Ready x s b a v) (n : Nat) :
    detector.fires (run x n) ↔ n=receiver s a v ∧ value (eval a b) v=true :=
  (reached h).detect (k:=0) rfl n

theorem widths (a c : List Step) :
    cost (a++c)=cost a+cost c ∧ travel (a++c)=travel a+travel c := by
  induction a with
  | nil => simp [cost,travel]
  | cons y a ih =>
    rcases y with ⟨q,k⟩
    simp only [List.cons_append,cost,travel,ih.1,ih.2,Nat.add_assoc]
    exact ⟨trivial,trivial⟩

theorem edited (h : Ready x s b (a++(q,k)::c) v) (n : Nat) :
    let p := atSite s (a++(q,k)::c) v
    let d := value (eval a b) q
    let T := s+(cost a+ticks q+318)
    let j := p-↑(travel a)-↑(ticks q)-318
    let y := interrupt (run x T) j
    detector.fires (run y n) ↔ n+T=receiver s (a++(q,k)::c) v ∧
      value (eval c (output k d ^^ low k d)) v=true := by
  have w := changed (a:=a) (q:=q) (k:=k) (r:=c) h
  dsimp only at w ⊢
  rw [←run_add] at w
  have u := (Word.plan w).reached (by
    rw [atSite,(widths a ((q,k)::c)).2,travel];omega)
  apply (Word.before u).detect
  rw [deadline,(widths a ((q,k)::c)).1,cost]
  omega

def row (F : Device) (t r : Nat) (w : List Bool) (a : List Step) (v : List Job) :=
  let s := t+duration r w
  F (Word.image r w (plan s a v)) (atSite s a v+↑(duration r w))

theorem attach (h : Offers F t b) (r : Nat) (w : List Bool) (a : List Step) (v : List Job) :
    Ready (row F t r w a v) (t+duration r w) (emits w b) a v := by
  let s := t+duration r w
  have u := Route.endAt (h (atSite s a v+↑(duration r w)) r w (plan s a v))
  rw [Int.add_sub_cancel,←run_add] at u
  exact u

theorem allTime (h : Offers F t b) (r : Nat) (w : List Bool) (a : List Step)
    (v : List Job) :
    let s := t+duration r w
    let y := row F t r w a v
    Past y (limit (deadline s a v) (deadline s a v)) ∧
      ∀n,detector.fires (run y n) ↔ n=receiver s a v ∧ value (eval a (emits w b)) v=true := by
  have g := attach h r w a v
  exact ⟨(reached g).past,detect g⟩

end Rule30.Grid.Revisit.Majority.Higher.Shift.Store.Fan.Beacon
