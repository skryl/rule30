import Rule30.GridRevisitMajorityHigherShiftWordRaw

/-!
The fixed detector receives the final OR of the actual beat
failures. No observation schedule is used to drive the program.
A one-cell diagnostic is taken after any selected transition.
-/
namespace Rule30.Grid.Revisit.Majority.Higher.Shift.Word
open Diagonal.Packets (readAt)
open LampStop.Borrow.Landing (Boundary Plan)
open LampStop.Borrow.Script (Job ticks code value)
open Rule30.Grid.Revisit.PhaseCounter.Dock (port date)
open HiddenTile.Register (detector)
open HiddenTile.Relay (put)
set_option maxHeartbeats 1100000
set_option Elab.async false

def finishAt (t r : Nat) (w : List Bool) := t+duration r w
def deadline (t r : Nat) (w : List Bool) (v : List Job) := finishAt t r w+(ticks v+1)
def target (t r : Nat) (w : List Bool) (v : List Job) := port (deadline t r w v)+↑(ticks v)
def origin (t r : Nat) (w : List Bool) (v : List Job) := target t r w v+↑(duration r w)
def jobs (t r : Nat) (w : List Bool) (v : List Job) :=
  LampStop.Borrow.Landing.wire (deadline t r w v) (code v)
def stock (t r : Nat) (w : List Bool) (v : List Job) := image r w (jobs t r w v)
def alarm (t r : Nat) (w : List Bool) (v : List Job) := date (deadline t r w v)

def Installed (x : Row) (b : Bool) (t r : Nat) (w : List Bool) (v : List Job) :=
  Route (run x t) (origin t r w v) b r w (jobs t r w v)
def report (x : Row) (t r : Nat) (w : List Bool) (v : List Job) :=
  ∃s,s<duration r w ∧ broken (run x t) (origin t r w v) s

variable {x : Row} {p : Int} {b a : Bool} {u w : List Bool} {v : List Job} {r t n : Nat}

theorem plan (h : Line x p (false,b) (LampStop.Borrow.Landing.wire n (code v))) :
    Plan x p b v n :=
  ⟨h.supply,by simpa [readAt,run] using h.pair⟩

theorem before (h : Boundary (run x t) n r b) : Boundary x n (t+r) b := by
  constructor
  · intro i l
    rw [run_add]
    exact h.west i l
  rw [run_add]
  exact h.control

theorem Installed.program (h : Installed x b t r w v) :
    Plan (run x (finishAt t r w)) (target t r w v) (emits w b) v (deadline t r w v) := by
  have z := Route.endAt h
  rw [origin,Int.add_sub_cancel,←run_add] at z
  exact plan z

theorem Installed.reached (h : Installed x b t r w v) :
    Boundary x (deadline t r w v) (deadline t r w v) (value (emits w b) v) :=
  before (h.program.reached rfl)

theorem Installed.past (h : Installed x b t r w v) :
    HiddenTile.Restart.Past x (LampStop.Borrow.Landing.limit (deadline t r w v) (deadline t r w v)) :=
  h.reached.past

theorem Installed.detect (h : Installed x b t r w v) (s : Nat) :
    detector.fires (run x s) ↔ s=alarm t r w v ∧ value (emits w b) v=true :=
  h.reached.detect (k:=0) rfl s

theorem Installed.stationary (h : Installed x b t r w []) (s : Nat) :
    detector.fires (run x s) ↔ s=alarm t r w [] ∧ report x t r w [] := by
  rw [h.detect,value,report,Route.hit h]

theorem Installed.firstOnly (h : Installed x b t r w []) :
    detector.eventually x ↔ report x t r w [] := by
  constructor
  · rintro ⟨t,z⟩
    exact ((h.stationary _).mp z).2
  intro e
  exact ⟨_,(h.stationary _).mpr ⟨rfl,e⟩⟩

theorem Installed.repair (h : Installed x b t r (u++a::w) v) (c : Bool) (s : Nat) :
    let T := t+(offset r u+1)
    let j := origin t r (u++a::w) v - ↑(offset r u+1:Nat)
    let y := run x T
    (y j,y (j+1))=(a,emits u b) ∧
      (detector.fires (run (put y j c) s) ↔
        s+T=alarm t r (u++a::w) v ∧ value (emits w (c || emits u b)) v=true) := by
  have g := Route.replaced h c
  dsimp only at g ⊢
  rw [run_add x]
  refine ⟨(Route.digit h).2.2,?_⟩
  have z := (plan g).reached (by unfold origin target;omega)
  apply (before z).detect
  unfold deadline finishAt duration offset age
  rw [List.length_append,List.length_cons]
  omega

theorem Installed.erase (h : Installed x false t r (u++true::w) []) (d : found u=false) (s : Nat) :
    let T := t+(offset r u+1)
    let j := origin t r (u++true::w) [] - ↑(offset r u+1:Nat)
    let y := run x T
    (y j,y (j+1))=(true,false) ∧
      (detector.fires (run (put y j false) s) ↔
        s+T=alarm t r (u++true::w) [] ∧ found w=true) := by
  have g := h.repair false s
  simp only [emits,d,value,Bool.false_or,Bool.or_false] at g
  exact g

end Rule30.Grid.Revisit.Majority.Higher.Shift.Word
