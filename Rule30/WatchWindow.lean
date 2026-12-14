import Rule30.WatchDeadline
import Rule30.WatchedTable

/-!
Pass from finite words to arbitrary right halves by restricting the
initial row to the cone of a putative hit. No periodicity, blankness or
computability assumption on the right half is required here.
-/
namespace Rule30.Watched.Control.Edge.Descent

def Fixed (s : Row) := ∀ i, i≤0 → s i=Watched.wall 0 i

def takeWord (s : Row) (d : Nat) :=
  pack (List.ofFn fun i : Fin d => s (1+(i.val:Int)))

theorem agrees {s : Row} (fixed : Fixed s) (d : Nat) :
    ∀ j, j≤(d:Int) → s j = state 0 (takeWord s d) j := by
  intro j h
  by_cases w : j≤0
  · rw [fixed _ w,Watched.left _ _ w]
  obtain ⟨k,rfl⟩ : ∃ k : Nat, j=1+(k:Int) := ⟨(j-1).toNat,by omega⟩
  rw [Watched.right,takeWord,pack_bit,List.getElem?_eq_getElem (by simp;omega)]
  simp

theorem narrow {s u : Row} {d : Nat} (h : ∀ j, j≤(d:Int) → s j=u j)
    (t : Nat) (j : Int) (le : j+t≤(d:Int)) : run s t j=run u t j := by
  induction t generalizing j with
  | zero => exact h _ (by omega)
  | succ t ih =>
    rw [run,run,Rule30.step,Rule30.step,ih _ (by omega),ih j (by omega),ih (j+1) (by omega)]

theorem same {s u : Row} {d t : Nat} (h : ∀ j, j≤(d:Int) → s j=u j)
    (lt : t<d) : alarm.fires (run s t) ↔ alarm.fires (run u t) := by
  rw [alarm_iff,alarm_iff,narrow h t 0 (by omega),narrow h t 1 (by omega)]

variable {m n : Nat} (b : Budget m) (p : Pace n) {s u : Row}

include b p in
theorem absolute (fixed : Fixed s) : alarm.eventually s ↔
    ∃ t < 4*(n+1)^m, alarm.fires (run s t) := by
  constructor
  · rintro ⟨k,fire⟩
    let d := k+4*(n+1)^m+1
    have e := agrees fixed d
    have goal := (same e (t:=k) (by dsimp [d];omega)).mp fire
    obtain ⟨t,lt,f⟩ := (Pace.deadline b p (takeWord s d)).mp ⟨k,goal⟩
    exact ⟨t,lt,(same e (t:=t) (by dsimp [d];omega)).mpr f⟩
  rintro ⟨t,_,hit⟩
  exact ⟨t,hit⟩

include b p in
theorem window (hs : Fixed s) (hu : Fixed u)
    (agree : ∀ i, 0<i → i≤(↑(4*(n+1)^m : Nat):Int) → s i=u i) :
    alarm.eventually s ↔ alarm.eventually u := by
  rw [absolute b p hs,absolute b p hu]
  have a : ∀ i, i≤(↑(4*(n+1)^m : Nat):Int) → s i=u i := by
    intro i hi
    by_cases h : i≤0
    · rw [hs _ h,hu _ h]
    exact agree _ (by omega) hi
  exact exists_congr fun _ => and_congr_right fun h => same a h

include b p in
theorem timing (fixed : Fixed s) {t : Nat} (h : First s t) :
    t < 4*(n+1)^m := by
  obtain ⟨u,lt,f⟩ := (absolute b p fixed).mp ⟨t,h.1⟩
  exact Nat.lt_of_not_ge fun ge => h.2 _ (Nat.lt_of_lt_of_le lt ge) f

include b p in
theorem digit (w : List Bool) :
    Halts Table.sweep Table.stop (Table.view (pack w)) ↔
    ∃ t<4*(n+1)^m, alarm.fires (run (code.row w) t) := by
  rw [Table.correct,Watched.encoded]
  exact Pace.deadline b p _

end Rule30.Watched.Control.Edge.Descent
