import Rule30.CyclicScanCanalCode

/-! The all-tick double low at site −26 is equivalent to
source halting. A one-cell intervention at the already generated
survival bit reverses this equivalence, with the same first date. -/
namespace Rule30.CyclicScan.Canal
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false

open Meter (splice)

def flip (y : Nat → Row) (s n : Nat) :=
  splice y s (CyclicBank.edit (y s) (contact n))

def first (y : Nat → Row) (t : Nat) := Meter.alarm y t ∧ ∀ i<t, ¬Meter.alarm y i

variable {s n : Nat} {y : Nat → Row}

theorem Linked.change (h : Linked y s n) :
    Linked (flip y s n) s n ∧ flip y s n s (contact n)=(!(y s (contact n))) := by
  refine ⟨⟨h.room,?_,?_,fun _ => splice.after _⟩,?_⟩
  · intro t l
    rw [flip,splice.left l]
    exact h.prior _ l
  · rw [flip,splice.same]
    apply h.panel.free
    intro i l;rw [CyclicBank.edit,if_neg (by unfold contact;omega)]
  rw [flip,splice.same,CyclicBank.edit,if_pos rfl]

theorem Linked.report (h : Linked y s n) (t : Nat) :
    first y t ↔ y s (contact n)=false ∧ t=26*laps s n+73 := by
  cases e : y s (contact n) with
  | true => exact iff_of_false (fun q => (h.negative e).active.2.2 t q.1) (by simp)
  | false =>
    obtain ⟨_,_,_,_,_,a,b⟩ := (h.positive e).release
    constructor
    · intro v
      exact ⟨rfl,Nat.le_antisymm (Nat.le_of_not_gt (fun p => v.2 _ p a))
        (Nat.le_of_not_gt (fun p => b _ p v.1))⟩
    rintro ⟨_,rfl⟩;exact ⟨a,b⟩

theorem Linked.alarm (h : Linked y s n) :
    (∃ t, Meter.alarm y t) ↔ y s (contact n)=false := by
  constructor
  · rintro ⟨t,p⟩
    exact Bool.eq_false_iff.mpr (fun e => (h.negative e).active.2.2 t p)
  intro e
  exact ⟨26*laps s n+73,((h.report _).mpr ⟨e,rfl⟩).1⟩

def date (r m : Nat) := 26*laps (Gate.stage m) (span r m)+73
def orbit (r : Nat) (v : List Bool) := run ((code r).row v)
def switched (r : Nat) (v : List Bool) :=
  flip (orbit r v) (Gate.stage (encode v).length) (span r (encode v).length)

theorem physical (r : Nat) (v : List Bool) :
    let m := (encode v).length
    let s := Gate.stage m
    let n := span r m
    Linked (orbit r v) s n ∧ orbit r v s (contact n)=Gate.survives (encode v) := by
  rw [orbit,encoded]
  exact ⟨linked (common r _) (panel _ _).1,(panel _ _).2⟩

theorem value (r : Nat) (v : List Bool) :
    orbit r v (Gate.stage (encode v).length) (contact (span r (encode v).length))=false ↔
      CyclicBank.Stops (CyclicBank.beginTape v) := by
  rw [(physical r v).2,stops];simp [Gate.survives]

theorem correct (r : Nat) (v : List Bool) :
    (∃ t, Meter.alarm (orbit r v) t) ↔ CyclicBank.Stops (CyclicBank.beginTape v) :=
  (physical r v).1.alarm.trans (value r v)

theorem exactDate (r : Nat) (v : List Bool) (t : Nat) :
    first (orbit r v) t ↔ CyclicBank.Stops (CyclicBank.beginTape v) ∧
      t=date r (encode v).length := by
  rw [(physical r v).1.report,value];rfl

theorem intervention (r : Nat) (v : List Bool) :
    ((∃ t, Meter.alarm (switched r v) t) ↔ ¬CyclicBank.Stops (CyclicBank.beginTape v)) ∧
    (∀ t, first (switched r v) t ↔ ¬CyclicBank.Stops (CyclicBank.beginTape v) ∧
      t=date r (encode v).length) := by
  obtain ⟨q,e⟩ := (physical r v).1.change
  unfold switched
  constructor
  · rw [q.alarm,e,←value r v];simp
  intro t
  rw [q.report,e,←value r v,date];simp

end Rule30.CyclicScan.Canal
