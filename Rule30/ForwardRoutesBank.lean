import Rule30.ForwardRoutesAlarm
import Rule30.ForwardSwitch

/-!
Use the five-cell compiler on the same panels. Prescribe A through
D and an independent response bit E at the first route load. A
different observation schedule on the very same cells gives the
two sweeps of ForwardSwitch.
-/
namespace Rule30.ForwardRoutes
open RingScan ForwardReach
open ForwardWall (Through)
open ForwardSwitch (Frame Input Prepared)

def Board.sow (b : Board) (w : Frame) :=
  passes (b.panel.store b.load w.tape) b.load

def Board.prepare (b : Board) (w : Frame) : Input :=
  ⟨b.panel.loaded (b.sow w),(b.panel.view (b.sow w) b.panel.first).targets⟩

variable {b : Board} {z : Tape} {w : Frame}

theorem Board.sown (b : Board) (w : Frame) :
    Through (b.sow w) b.base b.d ∧ b.panel.view (b.sow w) b.load=w := by
  constructor
  · apply ForwardReach.backward (t:=b.load)
    rw [sow,cancel]
    exact b.panel.prefix _ _
  · rw [ForwardSwitch.Block.view,sow,cancel]
    exact congrArg (fun u : Tape => Frame.mk ⟨u 0,u 1,u 2,u 3⟩ (u 4))
      (b.panel.unpack b.load w.tape)

theorem recover (a : Prepared b.panel z (b.prepare w)) :
    Through z (b.sow w) (b.panel.d+5) := by
  have g := (b.sown w).1
  have s : Through z (b.sow w) b.panel.d := fun i e => (a.low i e).trans (g i e).symm
  have m : Through z (b.sow w) (b.panel.d+3) := by
    apply ForwardReach.backward (t:=b.panel.start)
    intro i e
    by_cases u : i≤b.panel.d
    · exact s.time _ _ u
    rcases (show i=b.panel.d+1 ∨ i=b.panel.d+2 ∨ i=b.panel.d+3 by omega)
      with p|p|p <;> subst i
    · exact congrArg ForwardBalance.Triple.a a.load
    · exact congrArg ForwardBalance.Triple.b a.load
    · exact congrArg ForwardBalance.Triple.c a.load
  apply ForwardReach.backward (t:=b.panel.first)
  intro i e
  by_cases u : i≤b.panel.d+3
  · exact m.time _ _ u
  rcases (show i=b.panel.d+4 ∨ i=b.panel.d+5 by omega) with p|p <;> subst i
  · exact congrArg Pair.left a.other
  · exact congrArg Pair.right a.other

abbrev Program := Nat → Board → Frame

def settings (p : Program) : ForwardSwitch.Program :=
  fun i c => (Board.mk c).prepare (p i ⟨c⟩)

def bank (seed : Bool) (p : Program) (n : Nat) :=
  ForwardSwitch.compile seed (settings p) n

def board (seed : Bool) (p : Program) (i : Nat) : Board :=
  ⟨ForwardSwitch.station seed (settings p) i⟩

theorem built (seed : Bool) (p : Program) (i : Nat) : Active (board seed p i) :=
  (ForwardSwitch.built seed (settings p) i).1

theorem stored (seed : Bool) (p : Program) {i n : Nat} (e : i<n) :
    let b := board seed p i
    let z := (bank seed p n).x
    Through z b.base b.d ∧ b.panel.view z b.load=p i b ∧ b.input z=(p i b).raw := by
  let b := board seed p i
  let z := (bank seed p n).x
  have u : Prepared b.panel z (b.prepare (p i b)) := ForwardSwitch.bank seed (settings p) e
  have v : b.panel.view z b.load=p i b :=
    (ForwardSwitch.frame_same ((recover u).time b.load)).trans (b.sown (p i b)).2
  exact ⟨u.low,v,congrArg Frame.raw v⟩

theorem separate (seed : Bool) (p : Program) {i n : Nat} (e : i<n) :
    (board seed p i).d + 4265 < (board seed p n).d :=
  ForwardSwitch.disjoint seed (settings p) e

end Rule30.ForwardRoutes
