import Rule30.LampStopOctaveWatchClock

/-!
The counter monitor uses the opposite polarity. A low marker is at
the eastern end of the fixed detector. Its first two bits coincide
with those of the earlier monitor, so the same exclusion applies.
-/
namespace Rule30.LampStop.Octave.Meter
open HiddenFollow.Phase
open HiddenTile
open HiddenTile.Restart (Bar Past)
open Grid.Revisit.PhaseCounter.Delay.Scan (Mark pattern)

set_option maxRecDepth 8000
def word := Tap.edit (Tap.middle .high) false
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

theorem tail (h : detector.fires x) : Mark x 0 false := by
  intro i l
  have e := (by decide +kernel : ∀k : Fin 17,
    word.testBit (519+k.val)=(pattern false).testBit k.val) ⟨i,l⟩
  rw [show (0:Int)+↑i= -519+↑(519+i:Nat) by omega,(fires.mp h) _ (by omega)]
  exact e

theorem accept (h : Tap.Core x (-519) false) (m : Mark x 0 false) : detector.fires x := by
  obtain ⟨s,h⟩ := h
  have z : Tap.edit (Tap.middle s) false%2^536=word%2^536 := by
    have b := h.fixed 523 (by cases s <;> decide)
    have q := m 4 (by decide)
    rw [Fir.view,show (-519:Int)+(0+↑(523:Nat))=0+↑(4:Nat) by decide,q] at b
    cases s
    · exact False.elim ((by decide : (Tap.edit (Tap.middle .base) false).testBit 523≠
        (pattern false).testBit 4) b)
    · exact False.elim ((by decide : (Tap.edit (Tap.middle .low) false).testBit 523≠
        (pattern false).testBit 4) b)
    rfl
  apply fires.mpr
  intro k l
  have width : 536≤Tap.room s := by cases s <;> decide
  have f := h.fixed k (by omega)
  rw [Fir.view,Int.zero_add] at f
  have b := congrArg (fun n : Nat => n.testBit k) z
  simp only [Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and] at b
  exact f.symm.trans b

theorem quiet (h : Tap.Core x (-519) d) (p : Past x (-519)) (t : Nat) (l : 0<t) :
    ¬detector.fires (run x t) := by
  intro bad
  have q := fires.mp bad
  exact Watch.barred h p t l ⟨q 0 (by decide),q 1 (by decide)⟩

def first (x : Row) (t : Nat) :=
  detector.fires (run x t) ∧ ∀s,s<t → ¬detector.fires (run x s)

theorem no_hit {t : Nat} (m : Path.Report x 0 t true)
    (a : Tap.Core (run x t) (-519) true) (p : Past (run x t) (-519)) (u : Nat) :
    ¬detector.fires (run x u) := by
  rcases Nat.lt_trichotomy u t with l | rfl | l
  · exact fun z => m.1 u l false (tail z)
  · exact fun z => Bool.noConfusion ((m.2.1 false).mp (tail z))
  rw [show u=t+(u-t) by omega,run_add]
  exact quiet a p _ (by omega)

theorem found {t : Nat} (m : Path.Report x 0 t false) (a : Tap.Core (run x t) (-519) false) :
    first x t :=
  ⟨accept a ((m.2.1 false).mpr rfl),fun u l z => m.1 u l false (tail z)⟩

end Rule30.LampStop.Octave.Meter
