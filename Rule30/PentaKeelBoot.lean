import Rule30.PentaKeelLoad

/-! The startup length and the subsequent service ray depend only
on the input length. Neither is supplied to the observer. -/
namespace Rule30.Penta.Keel
open Sail (panel)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def beginRay : Nat → Nat
  | 0 => 0
  | r+1 => panel.distance r

def count (r : Nat) := 2*(beginRay r+r)
def station (m : Nat) := panel.distance (rank m)
def ready (m : Nat) := count (rank m+1)

theorem bound (r : Nat) : beginRay r≤panel.distance r := by
  cases r with
  | zero => exact Nat.zero_le _
  | succ r => exact distance r

variable (p : CTS.Program) (w : Word)
local notation "X" => panel.stream (seed w)

theorem reach {v : Word} {r : Nat} {f : Bool}
    (h : state p X (count r)=probe (beginRay r) r v f) :
    state p X (count (r+1))=
      commit (probe (panel.distance r) r v f) f (mark (seed w) r) := by
  have e : endAt (count r) (beginRay r) r=count (r+1) := by
    have := bound r
    rw [endAt,count,count,beginRay]
    omega
  rw [←e]
  exact advance p h (bound r)

theorem loaded (i : Nat) (l : i≤w.length) :
    state p X (count (2*i))=probe (beginRay (2*i)) (2*i) ((initial w).take i) false := by
  induction i with
  | zero =>
    change decode 0=_
    simp only [decode,if_pos rfl,List.take_zero];rfl
  | succ i ih =>
    have a := reach p w (ih (by omega))
    rw [continuation w i (by omega),decide_eq_true (show i<w.length by omega)] at a
    have b : state p X (count (2*i+1))=
        probe (beginRay (2*i+1)) (2*i+1) ((initial w).take i) false := by
      rw [a]
      simp only [commit,probe,Bool.false_eq_true,if_false,if_pos (by omega : 2*i%2=0),
        Bool.not_true,beginRay]
    have d := reach p w b
    rw [symbol w i (by omega)] at d
    rw [show 2*(i+1)=2*i+1+1 by omega,d,
      List.take_succ_eq_append_getElem (by simp [initial];omega : i<(initial w).length)]
    simp only [commit,probe,Bool.false_eq_true,if_false,if_neg (by omega : (2*i+1)%2≠0),
      beginRay]

theorem launch :
    state p (board w) (ready w.length)=
      service (station w.length) (rank w.length) (initial w) 0 0 := by
  have a := reach p w (loaded p w w.length (Nat.le_refl _))
  rw [continuation w _ (Nat.le_refl _),decide_eq_false (Nat.lt_irrefl _),
    List.take_of_length_le (by simp [initial])] at a
  have b : state p X (count (rank w.length))=
      probe (beginRay (rank w.length)) (rank w.length) (initial w) true := by
    rw [rank,a]
    simp only [commit,probe,Bool.false_eq_true,if_false,
      if_pos (by omega : 2*w.length%2=0),Bool.not_false,beginRay]
  exact reach p w b

end Rule30.Penta.Keel
