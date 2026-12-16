import Rule30.CyclicScanCount

/-! The first pattern occurs at a fixed offset per deletion after the
input. The installer only copies literals and depends on width. -/
namespace Rule30.CyclicScan.Count
open HiddenTile HiddenTile.Pace HiddenTile.Pace.Piece
open Ruler (frame)
set_option Elab.async false

open CyclicBank (move beginTape Stops program)

def haltedAt (v : List Bool) (i : Nat) :=
  CTS.halted (move (beginTape v) i) ∧ ∀ j,j<i → ¬CTS.halted (move (beginTape v) j)

theorem before (c : CTS.Config program) (i : Nat) (a : i<c.tape.length) :
    ¬CTS.halted (move c i) := by
  induction i generalizing c with
  | zero =>
    change c.tape≠[]
    intro h;rw [h] at a;cases a
  | succ i ih =>
    apply ih (CTS.next c)
    cases e : c.tape with
    | nil => rw [e] at a;cases a
    | cons b w =>
      rw [e,List.length_cons] at a
      simp only [CTS.next,e,List.length_append]
      split <;> simp_all <;> omega

theorem produced (w : Input) : (w.flatMap emit).length=2*(high w+low w) := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    rw [List.flatMap_cons,List.length_append,ih]
    rcases p with ⟨a,b⟩
    cases a <;> cases b <;> simp [emit,CyclicBank.act,high,low,List.count_cons] <;> omega

theorem drains (v : List Bool) (a : Stops (beginTape v)) :
    haltedAt v (v.length+2*low (encode v)) := by
  obtain ⟨b,c,_⟩ := rounds v
  have e := (stops v).mp a
  have r := produced (encode v)
  rw [e,Nat.zero_add] at r
  rw [←r]
  constructor
  · rw [CyclicBank.move.join,b,c]
    exact (exhausted _ _).mpr e
  intro j l
  by_cases u : j<v.length
  · exact before (beginTape v) j u
  rw [show j=v.length+(j-v.length) by omega,CyclicBank.move.join,b]
  exact before _ _ (by simp only [state];omega)

theorem exactSteps (v : List Bool) (i : Nat) :
    haltedAt v i ↔ Stops (beginTape v) ∧ i=v.length+2*low (encode v) := by
  constructor
  · intro e
    have h : Stops (beginTape v) := ⟨i,e.1⟩
    have g := drains v h
    exact ⟨h,Nat.le_antisymm (Nat.le_of_not_gt fun a => e.2 _ a g.1)
      (Nat.le_of_not_gt fun a => g.2 _ a e.1)⟩
  rintro ⟨h,rfl⟩
  exact drains v h

theorem elapsed (k : Nat) (v : List Bool) (i : Nat) :
    Balance.firstAt ((code k).row v) (date k (encode v).length 0+663*i) ↔
      haltedAt v (v.length+i) := by
  rw [first,exactSteps]
  apply and_congr_right'
  unfold date;omega

theorem occurs (k : Nat) (v : List Bool) (t : Nat) :
    Balance.firstAt ((code k).row v) t ↔
      ∃ i,t=date k (encode v).length 0+663*i ∧ haltedAt v (v.length+i) := by
  simp only [first,exactSteps]
  constructor
  · rintro ⟨h,e⟩;exact ⟨2*low (encode v),by unfold date at *;omega,h,rfl⟩
  rintro ⟨i,e,h,v⟩
  exact ⟨h,by unfold date at *;omega⟩

end Rule30.CyclicScan.Count
