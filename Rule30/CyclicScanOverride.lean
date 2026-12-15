import Rule30.CyclicScanReplace

/-! At an ordinary site the result of the full scan is already a
single physical bit. For every nonhalting input the surrounding row
accepts one change at that site as a legal new launch. -/
namespace Rule30.CyclicScan
open HiddenTile HiddenTile.Pace HiddenTile.Pace.Piece
open Ruler (frame)
set_option Elab.async false

open CyclicBank (edit)

def contact (m : Nat) := 204+14297*m

def Idle (x : Row) := Cold x 294 0 (Balance.blanks 3++(Balance.blanks 14++[middle]))

theorem idle {w : Input} (h : 0<high w) :
    Idle (run (board w) (contact w.length)) := by
  let t := contact w.length
  have a := waiting w [] t (by
    rw [List.append_nil];unfold t contact entry;omega)
  rw [List.append_nil] at a
  have b := a.phase_eq (q:=0) (by unfold t contact;omega)
  let c := Balance.blanks 3++(Balance.blanks 14++[middle])
  have s : stock []=c++[middle,middle] := rfl
  rw [s] at b
  have f := Balance.strip b
  have cw : width c=1404 := by decide
  rw [cw] at f
  apply Balance.cold
  rw [show width (Balance.blanks 3++(Balance.blanks 14++[middle]))=1404 by decide]
  intro i l
  have e := f i l
  rw [←upper _ _ _ (by unfold port deadline east;omega),frame,
    show east w.length w.length-↑(1404:Nat)+↑i+↑t=294-↑(1404:Nat)+↑i by
      unfold east t contact;omega] at e
  exact e

theorem marked {w : Input} (h : high w=0) :
    Strip (run (board w) (contact w.length)) 138 13 mark := by
  have a := installed w
  have k : pieces w=(tracks w++Balance.blanks 2)++
      (Balance.blanks 15++Balance.tail) := by
    rw [pieces,runway,List.append_assoc,List.append_assoc]
    rfl
  rw [k] at a
  have z := a.travel.word
  have b := bankSize w
  rw [ticks_append,width_append,(Balance.plain 2).1,(Balance.plain 2).2.1,
    show 68+(ticks (tracks w)+68*2)=contact w.length by unfold contact;omega] at z
  intro i l
  have q := z i l
  rw [←upper _ _ _ (by unfold launch port deadline;omega),frame,
    show launch w.length-↑(width (tracks w)+78*2)+↑i+↑(contact w.length)=138+↑i by
      unfold launch contact;omega] at q
  exact q

private theorem startWord : ∀ i : Fin 234,
    (HiddenTile.initial false).testBit i.val=
      ((Balance.image 0 (Balance.blanks 3)).testBit i.val ^^ decide (i.val=89)) := by
  decide +kernel

theorem Idle.trigger {x : Row} (h : Idle x) :
    x 149=false ∧ Installed (edit x 149) 60 (Balance.blanks 14++[middle]) := by
  unfold Idle at h
  have s : Strip x 60 234 (Balance.image 0 (Balance.blanks 3)) := Balance.strip h
  have u : Cold x 60 0 ((Balance.blanks 14++[middle])++[]) := by
    rw [List.append_nil]
    exact h.endOf
  have g : Strip x (60-↑(1170:Nat)) 1170 (Balance.image 0 (Balance.blanks 14++[middle])) :=
    Balance.strip u
  have b : x 149=false := (s 89 (by decide)).trans (by decide +kernel)
  refine ⟨b,?_,?_⟩
  · apply Balance.cold
    rw [show width (Balance.blanks 14++[middle])=1170 by decide]
    intro i hi
    rw [edit,if_neg (by omega),g i hi]
  intro i hi
  rw [edit,startWord ⟨i,hi⟩]
  dsimp only
  by_cases q : i=89
  · rw [if_pos (by omega),s i hi,decide_eq_true q];simp
  rw [if_neg (by omega),s i hi,decide_eq_false q];simp

theorem verdict (w : Input) : run (board w) (contact w.length) 149=decide (high w=0) := by
  by_cases h : high w=0
  · rw [decide_eq_true h]
    exact (marked h 11 (by decide)).trans (by decide)
  rw [decide_eq_false h]
  exact (idle (Nat.pos_of_ne_zero h)).trigger.1

end Rule30.CyclicScan
