import Rule30.WatchDecide
import Rule30.WatchTreePace
import Rule30.WatchCertificate.Root

/-!
Concrete uniform deadline for the Watched alarm. This is a statement
about one fixed left half-row and one two-site detector. It leaves
other backgrounds, other placements and other halting tests open.
-/
namespace Rule30.Watched.Bound
open Control Control.Edge Control.Edge.Descent

def limit : Nat := 4 * 123^87

theorem budget : Nonempty (Budget 87) := ⟨Tree.Count.allowance⟩
theorem pace : Nonempty (Pace 122) := ⟨Tree.clockPace⟩

theorem barrier (x d : Nat) (h : 87≤d) : ¬alarm.eventually (seed (d,x)) :=
  silent Tree.Count.allowance.rank Tree.Count.allowance.check
    (Nat.le_trans (Tree.Count.allowance.bound x) h)

theorem deadline {s : Row} (h : ∀ i, i≤0 → s i=Watched.wall 0 i) :
    alarm.eventually s ↔ ∃ t<limit, alarm.fires (run s t) :=
  absolute Tree.Count.allowance Tree.clockPace h

theorem raw (x : Nat) : alarm.eventually (state 0 x) ↔
    ∃ t<limit, alarm.fires (run (state 0 x) t) :=
  deadline fun _ le => Watched.left _ _ le

theorem first_time {s : Row} {t : Nat} (h : ∀ i, i≤0 → s i=Watched.wall 0 i)
    (f : First s t) : t<limit :=
  timing Tree.Count.allowance Tree.clockPace h f

theorem finite_prefix {s u : Row} (hs : Fixed s) (hu : Fixed u)
    (h : ∀ i, 0<i → i≤(limit:Int) → s i=u i) :
    alarm.eventually s ↔ alarm.eventually u :=
  window Tree.Count.allowance Tree.clockPace hs hu h

theorem word_time {w k : Nat} (live : Watched.live w k)
    (marked : mark (Watched.word w k)=true) : k+1<123^87 := by
  have f := (Watched.first_iff w (4*(k+1))).mpr ⟨k,rfl,live,marked⟩
  have l : 4*(k+1)<4*123^87 :=
    first_time (s:=row w) (fun _ le => Watched.left _ _ le) f
  exact Nat.lt_of_mul_lt_mul_left l

theorem table (w : List Bool) :
    Halts Table.sweep Table.stop (Table.view (pack w)) ↔
    ∃ t<limit, alarm.fires (run (code.row w) t) :=
  digit Tree.Count.allowance Tree.clockPace w

/-- The rank need only be evaluated while it is falling. -/
noncomputable def answer (x : Nat) := Tree.clockPace.answer 87 x

theorem never (x : Nat) :
    answer x=none ↔ ¬alarm.eventually (state 0 x) :=
  Pace.silent_iff Tree.Count.allowance Tree.clockPace x

theorem exact_time (x t : Nat) :
    answer x=some t ↔ First (state 0 x) t :=
  Pace.first_iff Tree.Count.allowance Tree.clockPace x t

theorem word_stop (w : Nat) :
    answer (w <<< 1)≠none ↔ Halts Watched.next done w := by
  rw [ne_eq,never,Classical.not_not]
  exact detects w

theorem digit_stop (w : List Bool) :
    answer (pack w <<< 1)≠none ↔ Halts Table.sweep Table.stop (Table.view (pack w)) := by
  rw [ne_eq,never,Classical.not_not,Table.correct,Watched.encoded]
  rfl

end Rule30.Watched.Bound
