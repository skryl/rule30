import Rule30.CompassBellApertureSevenSoundComparison

/-! The control source and the table with the longer appendant
have identical earlier command boundaries. The Queue reads the
marked command before the four-cell alarm and finishes it later. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Envelope.Pair
open Rotor.Front.Pair.Compass.Queue
open Flare
open Focus.Path renaming state → sourceAt
open Focus.Path (elapsed seed)

variable (q : Pair) (b : Bool)

def Live (i : Nat) := b=true → i≤q.index
def tape (i : Nat) := sourceAt q.plan.prog (q.raw b) i
def stateAt (i : Nat) := sourceAt q.prog (q.raw b) i
def start (i : Nat) := stamp (seed q.prog).P q.prog (q.raw b) i

theorem live {i : Nat} (h : q.Live b i) : Couple.Path q.plan (q.raw b) i := by
  cases b
  · exact q.sustained i
  intro j e
  have a := h rfl
  exact q.before j (by omega)

theorem copyAt {i : Nat} (h : q.Live b i) :
    q.stateAt b i=copy q.plan (q.tape b i) :=
  history (fun j l => (q.live b h j l).2)

theorem active {i : Nat} (h : q.Live b i) :
    Focus.Path.live q.prog (q.raw b) (i+1) := by
  intro j l
  have a : q.Live b j := fun z => Nat.le_trans (by omega) (h z)
  change ¬CTS.halted (q.stateAt b j)
  rw [q.copyAt b a]
  change ¬CTS.halted (q.tape b j)
  cases b
  · exact (q.sustained (j+1) j (by omega)).1
  rcases Nat.lt_or_eq_of_le (a rfl) with v|rfl
  · exact (q.before j v).1
  intro f
  have g := q.marked.2
  change (q.tape true _).tape.head?=some true at g
  rw [show (q.tape true _).tape=[] from f] at g
  contradiction

theorem moving {i : Nat} (h : q.Live b i) :
    let c := q.clock b
    let s := q.stateAt b i
    let a := elapsed q.prog (q.raw b) i
    c.State s a ∧ c.parse (c.row a) (3*i) s.tape=true ∧
    ∃ u,0<u ∧ (∀ d,c.RawMove (Fast.shape q.prog) (c.row a) d ↔ d=u) ∧
      a+u=elapsed q.prog (q.raw b) (i+1) ∧ c.State (CTS.next s) (a+u) :=
  Focus.Path.move (q.loaded b) (w:=q.raw b) rfl (q.active b h)

theorem reports {i : Nat} (h : q.Live b i) :
    (q.clock b).RawReport (Fast.shape q.prog) q.plan.mark.val i 0 ↔ q.plan.marked (q.tape b i) := by
  have g := ((q.clock b).rawMarkedStep (p:=target q.plan) (q.loaded b)
    ((q.clock b).start (p:=q.prog) (w:=q.raw b) rfl) i).symm
  change (q.clock b).RawReport _ _ _ _ ↔ (target q.plan).marked (q.stateAt b i) at g
  rw [q.copyAt b h] at g
  exact g

theorem sameAge {i : Nat} (h : q.Live b i) :
    elapsed q.prog (q.raw b) i=elapsed q.plan.prog (q.raw b) i := by
  unfold elapsed
  rw [show sourceAt q.prog (q.raw b) i=copy q.plan (q.tape b i) from q.copyAt b h]
  rfl

theorem markedAge : elapsed q.prog (q.raw true) q.index=q.age :=
  q.sameAge true (fun _ => Nat.le_refl _)

theorem markedTime : q.start true q.index=q.time := by
  rw [start,stamp,q.markedAge];rfl

theorem timer (j : Nat) (h : j≤q.time) :
    q.start true q.index<Shell.date q.time j ∧
    Shell.date q.time j<q.start true (q.index+1) ∧
    Break (view (q.code.row (q.raw true)) j) (Shell.date q.time j) := by
  have a : q.Live true q.index := fun _ => Nat.le_refl _
  have g : (target q.plan).marked (sourceAt (extend q.plan) (q.raw true) q.index) := by
    change (target q.plan).marked (q.stateAt true q.index)
    rw [q.copyAt true a]
    exact q.marked
  have l : Focus.Path.live q.prog (q.raw true) q.index :=
    fun k e => q.active true a k (by omega)
  have y := inside (seed q.prog).positive l g.2 (cushion g) (j:=j)
    (by change j≤q.start true q.index;rw [q.markedTime];exact h)
  rw [←q.markedTime] at h
  have r := Shell.across (q.entered true) j
  rw [Nat.zero_add] at r
  rw [q.encoded]
  refine ⟨?_,?_,Shell.broken r⟩
  · rw [←q.markedTime]
    exact y.1
  rw [←q.markedTime]
  exact y.2

end Rule30.Watched.Control.Seven.Edge.Sound.Envelope.Pair
