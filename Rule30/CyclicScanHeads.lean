import Rule30.CyclicScanSwitch

/-! During consumption of the entire first generated tape, the
source head at each simulation date is the raw bit at stationary
site −2. The dates are strictly increasing and the last simultaneous
materialization precedes every one of these reads. -/
namespace Rule30.CyclicScan
open HiddenTile HiddenTile.Pace HiddenTile.Pace.Piece
open Ruler (frame)
set_option Elab.async false

open CyclicBank (program beginTape move)

theorem queueHead (c : CTS.Config program) (i : Nat) (l : i<c.tape.length) :
    (move c i).tape.head?=some c.tape[i] := by
  induction i generalizing c with
  | zero =>
    rcases c with ⟨p,w⟩
    cases w with
    | nil => simp at l
    | cons => rfl
  | succ i ih =>
    rcases c with ⟨p,w⟩
    cases w with
    | nil => simp at l
    | cons a w =>
      change i+1<(a::w).length at l
      have a0 : i<w.length := by simp at l;exact l
      have e : i<(CTS.next (p:=program) ⟨p,a::w⟩).tape.length := by
        cases a <;> simp [CTS.next] <;> omega
      change (move (CTS.next (p:=program) ⟨p,a::w⟩) i).tape.head?=_
      rw [ih _ e]
      cases a
      · rfl
      change some ((w++program.rules p)[i]'(by simp;omega))=some w[i]
      rw [List.getElem_append_left a0]

theorem date.generated (v : List Bool) (i : Nat)
    (h : i<(dates (code.row v) (encode v).length).length) :
    date v (v.length+i)=(dates (code.row v) (encode v).length)[i] := by
  have p : v.length+i<(schedule v).length := by
    rw [schedule,List.length_append,List.length_map,List.length_range];omega
  rw [date,dif_pos p]
  unfold schedule
  rw [List.getElem_append_right (by simp)]
  simp [Nat.add_sub_cancel_left]

theorem head (v : List Bool) (i : Nat) (l : i<((encode v).flatMap emit).length) :
    let k := v.length+i
    (move (beginTape v) k).tape.head?=some (run (code.row v) (date v k) (-2)) := by
  have e : (dates (code.row v) (encode v).length).map (column (code.row v))=
      (encode v).flatMap emit := by rw [encoded,serial]
  have a : i<(dates (code.row v) (encode v).length).length := by
    rw [←e,List.length_map] at l;exact l
  have q := (rounds v).1
  dsimp only
  rw [CyclicBank.move.join,q,queueHead _ _ l,date.generated v i a]
  change some ((encode v).flatMap emit)[i]=_
  have b := congrArg (fun w => w[i]?) e
  change ((dates (code.row v) (encode v).length).map (column (code.row v)))[i]?=
    ((encode v).flatMap emit)[i]? at b
  rw [List.getElem?_map,List.getElem?_eq_getElem l,List.getElem?_eq_getElem a] at b
  exact b.symm

theorem readsAfterInput (v : List Bool) (i : Nat)
    (l : i<((encode v).flatMap emit).length) :
    fresh (encode v).length≤date v (v.length+i) ∧
    date v (v.length+i)<report (encode v).length := by
  let m := (encode v).length
  have e := congrArg List.length (serial (encode v))
  rw [List.length_map] at e
  have a : i<(dates (code.row v) (encode v).length).length := by
    rw [encoded,e];exact l
  have q := (order (code.row v) m 0 m).2 _ (List.getElem_mem a)
  rw [date.generated v i a]
  unfold fresh
  unfold m time report at *
  omega

end Rule30.CyclicScan
