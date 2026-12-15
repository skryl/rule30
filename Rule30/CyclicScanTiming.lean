import Rule30.CyclicScanFIFO

/-! A witness to timing, without any changes to the orbit. Occupied
dates come from site 0. Every represented source step has positive
duration. The list ends before the first possible alarm. -/
namespace Rule30.CyclicScan
open HiddenTile HiddenTile.Pace HiddenTile.Pace.Piece
open Ruler (frame)
set_option Elab.async false

def Ordered (a b : Nat) (l : List Nat) :=
  l.Pairwise (· < ·) ∧ ∀ j∈l, a≤j ∧ j<b

theorem Ordered.join {a b c : Nat} {u v : List Nat}
    (h : Ordered a b u) (g : Ordered b c v) (l : a≤b) (r : b≤c) :
    Ordered a c (u++v) := by
  refine ⟨List.pairwise_append.mpr ⟨h.1,g.1,?_⟩,?_⟩
  · intro i hi j hj;exact Nat.lt_of_lt_of_le (h.2 i hi).2 (g.2 j hj).1
  intro i e
  rcases List.mem_append.mp e with f|f
  · have := h.2 i f;omega
  have := g.2 i f;omega

theorem pairOrder (x : Row) (t b : Nat) (l : t+6<b) : Ordered t b (pairDates x t) := by
  rw [pairDates]
  split
  · simp [Ordered];omega
  simp [Ordered]

theorem order (x : Row) (n i m : Nat) :
    Ordered (time n i) (time n (i+m)) (gather (pairDates x) n i m) := by
  induction m generalizing i with
  | zero => simp [Ordered,gather]
  | succ m ih =>
    rw [gather,show i+(m+1)=i+1+m by omega]
    have a := pairOrder x (time n i) (time n i+510) (by omega)
    have b := pairOrder x (time n i+510) (time n (i+1)) (by unfold time;omega)
    exact (a.join b (by omega) (by unfold time;omega)).join (ih (i+1))
      (by unfold time;omega) (by unfold time;omega)

def schedule (v : List Bool) :=
  (List.range v.length).map (17*·) ++ dates (code.row v) (encode v).length
def finalDate (v : List Bool) := if v=[] then 0 else report (encode v).length
def date (v : List Bool) (n : Nat) :=
  if l : n<(schedule v).length then (schedule v)[n] else finalDate v+(n-(schedule v).length)

theorem schedule.size (v : List Bool) :
    (schedule v).length=v.length+((encode v).flatMap emit).length := by
  have q := congrArg List.length (serial (encode v))
  rw [List.length_map] at q
  rw [schedule,List.length_append,List.length_map,List.length_range,encoded,q]

theorem schedule.ordered (v : List Bool) : Ordered 0 (finalDate v) (schedule v) := by
  by_cases z : v=[]
  · subst v;simp [schedule,dates,gather,encode,CyclicBank.split,Ordered]
  let m := (encode v).length
  have n : v.length≤2*m := units v
  have a : Ordered 0 (time m 0) ((List.range v.length).map (17*·)) := by
    constructor
    · rw [List.pairwise_map]
      exact List.pairwise_lt_range.imp (by intro i j l;omega)
    intro i e
    obtain ⟨j,l,rfl⟩ := List.mem_map.mp e
    have := List.mem_range.mp l
    unfold time;omega
  have b : Ordered (time m 0) (report m) (dates (code.row v) m) := by
    have q := order (code.row v) m 0 m
    exact ⟨q.1,fun j e => by have := q.2 j e;unfold time report at *;omega⟩
  rw [finalDate,if_neg z]
  exact a.join b (by omega) (by unfold time report;omega)

theorem date.step (v : List Bool) (n : Nat) : date v n<date v (n+1) := by
  have h := schedule.ordered v
  unfold date
  split
  next a =>
    split
    next b => exact List.pairwise_iff_getElem.mp h.1 n (n+1) a b (by omega)
    have e := (h.2 (schedule v)[n] (List.getElem_mem a)).2
    omega
  split <;> omega

theorem date.bound (v : List Bool) (n : Nat) (l : n≤(schedule v).length) :
    date v n≤report (encode v).length := by
  have a : finalDate v≤report (encode v).length := by unfold finalDate;split <;> omega
  rw [date]
  split
  next e =>
    have := ((schedule.ordered v).2 (schedule v)[n] (List.getElem_mem e)).2
    omega
  omega

theorem date.input (v : List Bool) (n : Nat) (l : n<v.length) :
    date v n=17*n := by
  rw [date,dif_pos (by rw [schedule.size];omega)]
  unfold schedule
  rw [List.getElem_append_left (by simp [l]),List.getElem_map,List.getElem_range]

theorem date.start (v : List Bool) : date v 0=0 := by
  cases v with
  | nil => simp [date,schedule,dates,gather,encode,CyclicBank.split,finalDate]
  | cons a v => exact date.input _ _ (by simp)

end Rule30.CyclicScan
