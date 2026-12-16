import Rule30.BobbinWeftTiming

/-! Both inputs go into a finite patch between the common wall and
blank backgrounds. The fixed 01 detector runs from the first command. -/
namespace Rule30.ForwardLoom.Bobbin.Weft
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Copper.GuardDuet (Board)
set_option Elab.async false
set_option maxRecDepth 12000

variable (p : Task) (x y : Word)

theorem early : date p x y 0<(rig p x y.length).opening := by
  have h := (matched p x y).interval
  have u : date p x y 0<date p x y (index p x.length y.length) :=
    (matched p x y).ordered _ _ (by unfold index lead;omega)
      (show index p x.length y.length≤index p x.length y.length+1 by omega)
  apply Nat.lt_trans u
  have v := h.2.1
  rw [←h.1] at v
  exact v

def setup : Copper.GuardTrack.Origin where
  board := rig p x y.length
  tape := seed p x y
  ready := by
    have e := (matched p x y).interval
    exact Nat.le_of_lt (Nat.lt_trans (early p x y) (Nat.lt_trans e.2.2.1 e.2.2.2))

def encoding (n : Nat) := Copper.GuardTrack.load (fun w => setup p (w.take n) (w.drop n))
def row := Copper.GuardTrack.initialRow (setup p x y)
def time (i : Nat) := date p x y i-date p x y 0
def due := (rig p x y.length).due-date p x y 0
def now (i : Nat) := run (row p x y) (time p x y i)

theorem installed : (encoding p x.length).row (x++y)=row p x y := by
  rw [encoding,Copper.GuardTrack.loaded]
  rw [List.take_left,List.drop_left]
  rfl

theorem origin : row p x y=run (rig p x y.length).row (date p x y 0) := rfl

theorem later (t : Nat) (e : date p x y 0≤t) :
    run (row p x y) (t-date p x y 0)=run (rig p x y.length).row t := by
  rw [origin,←run_add,Nat.add_sub_of_le e]

theorem started {i : Nat} (u : active p x y i) :
    now p x y i=run (rig p x y.length).row (date p x y i) := by
  refine later p x y (date p x y i) ?_
  cases i with
  | zero => exact Nat.le_refl _
  | succ i => exact Nat.le_of_lt ((rig p x y.length).orderedAt u (show 0<i+1 by omega))

theorem earlier {i j : Nat} (u : active p x y j) (v : i<j) :
    time p x y i<time p x y j := by
  have a : date p x y i<date p x y j := (rig p x y.length).orderedAt u v
  have b : date p x y 0<date p x y j := (rig p x y.length).orderedAt u (show 0<j by omega)
  unfold time
  omega

theorem starts : now p x y 0=row p x y := by rw [now,time,Nat.sub_self,run]

theorem prior (t : Nat) (l : t<due p x y) : ¬Watched.alarm.fires (run (row p x y) t) := by
  rw [origin,←run_add]
  exact (rig p x y.length).noPremature _ (by unfold due at l;omega)

theorem report (a : p.accept x=true) : Watched.Control.First (row p x y) (due p x y) := by
  have e := Nat.lt_trans (early p x y) (Copper.GuardTrack.after _)
  refine ⟨?_,prior p x y⟩
  rw [due,later _ _ _ _ (Nat.le_of_lt e)]
  exact ((rig p x y.length).report ((labels _ _ _).1.trans a)).1

theorem quiet (a : p.accept x=false) (t : Nat) : ¬Watched.alarm.fires (run (row p x y) t) := by
  rw [origin,←run_add]
  exact (rig p x y.length).never ((labels _ _ _).1.trans a) _

theorem detector : Watched.alarm.eventually (row p x y) ↔ p.accept x=true := by
  cases e : p.accept x
  · exact iff_of_false (fun ⟨t,m⟩ => quiet _ _ _ e t m) (by decide)
  exact iff_of_true ⟨_,(report _ _ _ e).1⟩ rfl

theorem sound : Watched.alarm.eventually (row p x y) ↔
    Halts CTS.next CTS.halted (CTS.initial source (seed p x y)) := by
  rw [detector]
  exact ⟨fun h => ⟨_,(last _ _ _ _).mpr ⟨h,Nat.le_refl _⟩⟩,
    fun ⟨i,z⟩ => ((last _ _ _ i).mp z).1⟩

theorem completion (a : p.accept x=true) :
    time p x y (endAt p x.length y.length)<due p x y := by
  have := Nat.lt_trans (early p x y) (Copper.GuardTrack.after _)
  have := before p x y a
  unfold time due
  omega

end Rule30.ForwardLoom.Bobbin.Weft
