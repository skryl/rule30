import Rule30.LampStopOctaveLookupMachine
import Rule30.HiddenTileRestartGrowth

/-!
An all-time listener for a variable arrival. The 17-cell first report
is the east end of a fixed 536-cell word. On a miss, place a checkerboard
to the west at the last possible arrival. The first two cells of the
word then reject forever, irrespective of the eastern continuation.
-/
namespace Rule30.LampStop.Octave.Watch
open HiddenFollow.Phase
open HiddenTile
open HiddenTile.Restart (Bar Past)
open Grid.Revisit.PhaseCounter.Delay.Scan (Mark pattern)

set_option maxRecDepth 8000
def word := Tap.edit (Tap.middle .base) true
def detector : Detector where
  start := -519
  pattern := List.ofFn fun i : Fin 536 => word.testBit i.val
  nonempty := by
    intro h
    have e := congrArg List.length h
    rw [List.length_ofFn,List.length_nil] at e
    omega

variable {x : Row} {d : Bool}

theorem fires : detector.fires x ↔ Strip x (-519) 536 word := by
  simp only [Detector.fires,detector,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  constructor
  · intro h i hi
    exact h ⟨i,by rw [List.length_ofFn];omega⟩
  intro h i
  exact h i.val i.isLt

theorem tail (h : detector.fires x) : Mark x 0 true := by
  intro i l
  have e := (by decide +kernel : ∀k : Fin 17,
    word.testBit (519+k.val)=(pattern true).testBit k.val) ⟨i,l⟩
  rw [show (0:Int)+↑i= -519+↑(519+i:Nat) by omega,(fires.mp h) _ (by omega)]
  exact e

theorem accept (h : Tap.Core x (-519) true) (m : Mark x 0 true) : detector.fires x := by
  obtain ⟨s,h⟩ := h
  have g : s≠.high := by
    intro e
    subst s
    have b := h.fixed 523 (by decide)
    have q := m 4 (by decide)
    rw [Fir.view,show (-519:Int)+(0+↑(523:Nat))=0+↑(4:Nat) by decide,q] at b
    exact (by decide : (Tap.edit (Tap.middle .high) true).testBit 523≠
      (pattern true).testBit 4) b
  have z : Tap.edit (Tap.middle s) true%2^536=word%2^536 := by
    cases s <;> first | contradiction | decide +kernel
  apply fires.mpr
  intro k l
  have width : 536≤Tap.room s := by cases s <;> decide
  have f := h.fixed k (by omega)
  rw [Fir.view,Int.zero_add] at f
  have b := congrArg (fun n : Nat => n.testBit k) z
  simp only [Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and] at b
  exact f.symm.trans b

theorem dark (h : Tap.Core x (-519) d) :
    x (-519)=false ∧ x (-518)=false ∧ x (-517)=false ∧ x (-516)=false := by
  obtain ⟨s,h⟩ := h
  have z : ∀k : Fin 4,(Tap.edit (Tap.middle s) d).testBit k.val=false :=
    by cases s <;> cases d <;> decide +kernel
  have g (k : Fin 4) : x (-519+↑k.val)=false := by
    have w := k.isLt
    have l : 4≤Tap.room s := by cases s <;> decide
    have b := h.fixed k.val (by omega)
    rw [Fir.view,Int.zero_add] at b
    exact b.symm.trans (z k)
  exact ⟨g 0,g 1,g 2,g 3⟩

theorem barred (h : Tap.Core x (-519) d) (p : Past x (-519)) (t : Nat) (l : 0<t) :
    ¬(run x t (-519)=false ∧ run x t (-518)=false) := by
  obtain ⟨a,b,c,g⟩ := dark h
  have left : x (-520)=true := p (-520) (by decide)
  have a1 : run x 1 (-519)=true := by
    change localRule (x (-520)) (x (-519)) (x (-518))=true
    rw [left,a,b];rfl
  intro bad
  by_cases e : t=1
  · subst t
    exact Bool.false_ne_true (bad.1.symm.trans a1)
  have b1 : run x 1 (-518)=false := by
    change localRule (x (-519)) (x (-518)) (x (-517))=false
    rw [a,b,c];rfl
  have c1 : run x 1 (-517)=false := by
    change localRule (x (-518)) (x (-517)) (x (-516))=false
    rw [b,c,g];rfl
  have a0 : Bar x 0 (-522-↑t) (-520) := fun i _ z => p i (by omega)
  have a2 : Bar x 2 (-520-↑t) (-518) := by
    intro i lo hi
    by_cases s : i≤ -520
    · exact a0.move (by decide) 2 i (by omega) s
    by_cases r : i= -519
    · subst i
      change localRule (run x 1 (-520)) (run x 1 (-519)) (run x 1 (-518))=false
      rw [a0.move (by decide) 1 (-520) (by omega) (by decide),a1,b1]
      rfl
    rw [show i= -518 by omega]
    change localRule (run x 1 (-519)) (run x 1 (-518)) (run x 1 (-517))=true
    rw [a1,b1,c1];rfl
  have f := a2.move (by decide) (t-2) (-518) (by omega) (by decide)
  rw [Nat.add_sub_of_le (by omega)] at f
  exact Bool.false_ne_true (bad.2.symm.trans f)

theorem quiet (h : Tap.Core x (-519) d) (p : Past x (-519)) (t : Nat) (l : 0<t) :
    ¬detector.fires (run x t) := by
  intro bad
  have q := fires.mp bad
  exact barred h p t l ⟨q 0 (by decide),q 1 (by decide)⟩

end Rule30.LampStop.Octave.Watch
