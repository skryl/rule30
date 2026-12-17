import Rule30.BobbinHingeTiming

/-! The literal controls go into a finite patch between the common wall and
blank backgrounds. The fixed 01 detector runs from the first command. -/
namespace Rule30.ForwardLoom.Bobbin.Hinge
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Copper.GuardDuet (Board)
set_option Elab.async false
set_option maxRecDepth 12000

variable (p : Test) (x : Word)

def setup : Copper.GuardTrack.Origin where
  board := rig p x
  tape := p.input x
  ready := by
    have e := (matched p x).interval
    exact Nat.le_of_lt (Nat.lt_trans (early p x) (Nat.lt_trans e.2.2.1 e.2.2.2))

def encoding (p : Test) := Copper.GuardTrack.load (setup p)
def row := Copper.GuardTrack.initialRow (setup p x)
def time (i : Nat) := date p x i-date p x 0
def due := (rig p x).due-date p x 0
def now (i : Nat) := run (row p x) (time p x i)

theorem installed : (encoding p).row x=row p x := by
  exact Copper.GuardTrack.loaded _ _

theorem origin : row p x=run (rig p x).row (date p x 0) := rfl

theorem later (t : Nat) (e : date p x 0≤t) :
    run (row p x) (t-date p x 0)=run (rig p x).row t := by
  rw [origin,←run_add,Nat.add_sub_of_le e]

theorem started {i : Nat} (u : active p x i) :
    now p x i=run (rig p x).row (date p x i) := by
  refine later p x (date p x i) ?_
  cases i with
  | zero => exact Nat.le_refl _
  | succ i => exact Nat.le_of_lt ((rig p x).orderedAt u (show 0<i+1 by omega))

theorem earlier {i j : Nat} (u : active p x j) (v : i<j) :
    time p x i<time p x j := by
  have a : date p x i<date p x j := (rig p x).orderedAt u v
  have b : date p x 0<date p x j := (rig p x).orderedAt u (show 0<j by omega)
  unfold time
  omega

theorem starts : now p x 0=row p x := by rw [now,time,Nat.sub_self,run]

theorem prior (t : Nat) (l : t<due p x) : ¬Watched.alarm.fires (run (row p x) t) := by
  rw [origin,←run_add]
  exact (rig p x).noPremature _ (by unfold due at l;omega)

theorem report (a : p.accept x=true) : Watched.Control.First (row p x) (due p x) := by
  have e := Nat.lt_trans (early p x) (Copper.GuardTrack.after _)
  refine ⟨?_,prior p x⟩
  rw [due,later _ _ _ (Nat.le_of_lt e)]
  exact ((rig p x).report ((labels _ _).1.trans a)).1

theorem quiet (a : p.accept x=false) (t : Nat) : ¬Watched.alarm.fires (run (row p x) t) := by
  rw [origin,←run_add]
  exact (rig p x).never ((labels _ _).1.trans a) _

theorem detector : Watched.alarm.eventually (row p x) ↔ p.accept x=true := by
  cases e : p.accept x
  · exact iff_of_false (fun ⟨t,m⟩ => quiet _ _ e t m) (by decide)
  exact iff_of_true ⟨_,(report _ _ e).1⟩ rfl

theorem sound : Watched.alarm.eventually (row p x) ↔
    Halts CTS.next CTS.halted (CTS.initial source (p.input x)) := by
  rw [detector]
  exact ⟨fun h => ⟨_,p.enough x h⟩,fun ⟨i,z⟩ => p.correct x i z⟩

theorem completion (a : p.accept x=true) :
    ∃ i,active p x i ∧ line source (p.input x) i=[] ∧
      launch p x<i ∧ time p x i<(rig p x).opening-date p x 0 ∧ time p x i<due p x := by
  obtain ⟨i,q,e,h,_,b⟩ := exhaust p x a
  have g := early p x
  have k := Copper.GuardTrack.after (rig p x)
  exact ⟨i,q,e,h,by unfold time;omega,by unfold time due;omega⟩

end Rule30.ForwardLoom.Bobbin.Hinge
