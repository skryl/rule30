import Rule30.DoubleTapePentRadixClockWire

/-!
Change a single pending 1 to zero. The actual column then agrees
with the empty-queue column, at every later tick. This includes
the entire remainder of the pass containing the intervention.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Radix.Fifo.Clock
open Beat (trace)
set_option Elab.async false

def altered (p : Cycle) (s : State) (i : Nat) (right : Bool) :=
  Recurrent.toggle (issued p s i) (position right)
def column (p : Cycle) (s : State) (i : Nat) (right : Bool) (t : Nat) :=
  if t<date i then trace (board p s) t else trace (altered p s i right) (t-date i)

def Target (p : Cycle) (s : State) (i : Nat) (right : Bool) :=
  flip right (pins (state p s i))=(false,false)

def alternate (p : Cycle) (i : Nat) := marker (turn p i)

variable {p : Cycle} {s r : State} {i t : Nat} {right : Bool} {q : Block}

theorem edit_site (p : Cycle) (s : State) (i : Nat) (right : Bool) (j : Int) :
    altered p s i right j≠run (board p s) (date i) j ↔ j=position right :=
  Recurrent.toggle_one _ _ _

theorem edit_read (p : Cycle) (s : State) (i : Nat) (right : Bool) :
    let z := altered p s i right
    (run z 4 (-251)=run (issued p s i) 4 (-251) ↔ right=true) ∧
    (run z 5 (-251)=run (issued p s i) 5 (-251) ↔ right=false) := by
  have a := offer p s i
  have e := (a.edit right).read
  dsimp only [altered]
  rw [e.1,e.2,a.read.1,a.read.2]
  cases right <;> simp [flip]

theorem splice (e : flip right (pins (state p s i))=pins (state p r i))
    (l : date i<t) : column p s i right t=trace (board p r) t := by
  have a := (offer p s i).edit right
  rw [e] at a
  have h := a.same (offer p r i) (t:=t-date i) (by omega)
  rw [column,if_neg (by omega),altered,h,trace,issued,←run_add,Nat.add_sub_of_le (by omega)]
  rfl

theorem alternate_run (p : Cycle) (i n : Nat) :
    state p (alternate p i) n=marker (turn p i ^^ turn p n) := by
  have e : state p (alternate p i) 0=marker (turn p i) := rfl
  have h := on_marker e n
  rw [Nat.zero_add,show turn p 0=false by simp [turn],Bool.xor_false] at h
  exact h

theorem Target.splice (h : Target p s i right) (l : date i<t) :
    column p s i right t=trace (board p (alternate p i)) t := by
  apply Clock.splice _ l
  rw [alternate_run,Bool.xor_self,h]
  rfl

theorem Target.breaks (h : Target p s i right) (l : date i<t) :
    changed p (column p s i right) t ↔ t%6566=1253 := by
  rw [changed,h.splice (by omega : date i<6566*p.size+t),h.splice l]
  have g := PeriodTest.all_ticks (regular p) (repeats p) (alternate p i) t
  refine g.trans (and_iff_left ?_)
  let n := t/6566
  change ¬(state p (alternate p i) (n+p.size+1)=0 ↔
    state p (alternate p i) (n+1)=0)
  rw [show n+p.size+1=n+1+p.size by omega,opposite (alternate_run p i (n+1)),
    alternate_run,marker_zero,marker_zero]
  cases turn p i <;> cases turn p (n+1) <;> decide

def events (p : Cycle) (s : State) (i : Nat) (j : Nat) :=
  if j<i then sample p s j else sample p (alternate p i) j

theorem Target.view (h : Target p s i right) :
    PeriodTest.Pulse.View (column p s i right) (events p s i) := by
  intro j t lo hi
  rw [events]
  by_cases e : j<i
  · rw [if_pos e,column,if_pos (by unfold date;omega)]
    exact PeriodTest.Pulse.view (regular p) s j t lo hi
  rw [if_neg e,h.splice (by unfold date;omega)]
  exact PeriodTest.Pulse.view (regular p) _ j t lo hi

theorem Target.pulse (h : Target p q.phase i right)
    (a : ¬Halts CTS.next CTS.halted (CTS.initial p.program q.bits)) (t : Nat) :
    PeriodTest.Pulse.complete (column p q.phase i right) t ↔
      ∃ j,t=6566*j+6034 ∧ i≤j ∧ turn p i=turn p (j+1) := by
  rw [h.view.complete]
  apply exists_congr
  intro j
  rw [events]
  by_cases e : j<i
  · have d : sample p q.phase j≠0 := quiet (fun f => a ⟨j+1,f⟩)
    simp [e,d,Nat.not_le.mpr e]
  have w : sample p (alternate p i) j=marker (turn p i ^^ turn p (j+1)) := alternate_run p i _
  rw [if_neg e,w,marker_zero]
  simp only [Nat.le_of_not_gt e,true_and]
  cases turn p i <;> cases turn p (j+1) <;> simp

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Radix.Fifo.Clock
