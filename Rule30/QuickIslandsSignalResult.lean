import Rule30.QuickIslandsSignalWords
import Rule30.QuickIslandsPersistence

/-! Scanning from tick zero with no clock or address input.
The results apply to any plan, including an infinite plan. -/
namespace Rule30.Quick.Islands.Signal

def message (X : Nat → Row) (t : Nat) (b : Bool) :=
  announced X t=true ∧ X (t+5) 1=b

variable {P : Plan} {V : Nat → Bool} {X : Nat → Row}

theorem frames (h : series P V X) (t : Nat) (b : Bool) :
    message X t b ↔ ∃ k,(P k).second=true ∧ (P k).report (V k)=b ∧ t=240*k+73 := by
  rw [message,parse h t]
  constructor
  · rintro ⟨⟨k,a,rfl⟩,x⟩
    exact ⟨k,a,(data h k).symm.trans x,rfl⟩
  rintro ⟨k,a,c,rfl⟩
  exact ⟨⟨k,a,rfl⟩,(data h k).trans c⟩

theorem reports (h : series P V X) (t : Nat) :
    hit X t=true ↔ ∃ k,(P k).report (V k)=true ∧ t=240*k+73 := by
  constructor
  · intro y
    have a := (within h (t/240) (t%240) (by omega)).2
    rw [Nat.div_add_mod,y,eq_comm,Bool.and_eq_true,decide_eq_true_eq] at a
    exact ⟨_,a.1,by omega⟩
  rintro ⟨k,b,rfl⟩
  rw [(within h k 73 (by decide)).2,b];rfl

theorem same_hit (h : series P V X) (t : Nat) :
    message X t true ↔ hit X t=true := by
  rw [frames h,reports h]
  apply exists_congr
  intro k
  simp only [Op.report,Bool.and_eq_true]
  exact ⟨fun a => a.2,fun a => ⟨a.1.1,a⟩⟩

theorem physical_hit {u : Row} {v : Bool} (h : State (rail P 0) v u) (t : Nat) :
    hit (run u) t=true ↔ watch.fires (run u (t+4)) := by
  rw [reports (normal h),outputs h]
  apply exists_congr
  intro k
  rw [show t+4=240*k+77 ↔ t=240*k+73 by omega]

theorem physical_all {u : Row} {v : Bool} (h : State (rail P 0) v u) (t : Nat) :
    watch.fires (run u t) ↔ ∃ s, t=s+4 ∧ hit (run u) s=true := by
  constructor
  · intro e
    have y := (outputs h t).mp e
    obtain ⟨k,_,a⟩ := y
    exact ⟨t-4,by omega,(physical_hit h _).mpr (by rwa [show t-4+4=t by omega])⟩
  rintro ⟨s,rfl,l⟩
  exact (physical_hit h s).mp l

theorem either_column {u : Row} {v : Bool} (h : State (rail P 0) v u) :
    (∃ t,message (run u) t true) ↔ watch.eventually u := by
  constructor
  · rintro ⟨t,a⟩
    exact ⟨_,(physical_hit h t).mp ((same_hit (normal h) t).mp a)⟩

  rintro ⟨t,a⟩
  obtain ⟨s,_,e⟩ := (physical_all h t).mp a
  exact ⟨_,(same_hit (normal h) s).mpr e⟩

open Tag

theorem all_marks (d : Layout) (w : Tape) (t : Nat) :
    hit (run (d.install w)) t=true ↔
      (∃ i,Direct w i ∧ t+4=d.when (firstSlot i)) ∨
      (∃ i,Later w i ∧ t+4=d.when (secondSlot w i)) := by
  rw [←d.scans w (t+4),d.same_row,physical_hit (placed _ _)]

theorem correct (d : Layout) (w : Tape) :
    (∃ t,message (run (d.install w)) t true) ↔
      Halts CTS.next target.marked (CTS.initial Tag.machine w) := by
  rw [←d.correct w,d.same_row]
  exact either_column (placed _ _)

end Rule30.Quick.Islands.Signal
