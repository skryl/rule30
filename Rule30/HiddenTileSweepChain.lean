import Rule30.HiddenTileSweepExact

/-! Every command runs, even after earlier full alarms. This
includes arbitrary query lengths, thresholds and list lengths. -/
namespace Rule30.HiddenTile.Sweep
open Curtain (Query done Quiet detector time)
open Siren (Active endRow)

def chain (p : Nat) : List Query → Row
  | [] => endRow p
  | q::rs => plant q.threshold q.word (Siren.width rs) (chain p rs)

def period (q : Query) (rs : List Query) := delay q.threshold q.word.length (Siren.width rs)
def duration : List Query → Nat
  | [] => 0
  | q::rs => period q rs+duration rs

def State (p : Nat) (rs : List Query) (x : Row) :=
  match rs with
  | [] => Active p x
  | _::_ => Restart.Matches x (chain p rs) (Siren.width rs)

variable {p : Nat} {x : Row} {q : Query} {rs : List Query}

theorem valid (p : Nat) : ∀ rs : List Query, Quiet (chain p rs) (Siren.width rs)
  | [] => Siren.Entry.quiet p
  | q::rs => quiet q.threshold q.word (Siren.width rs) (chain p rs)

theorem long (rs : List Query) : 108≤Siren.width rs := by
  cases rs <;> rw [Siren.width] <;> first | decide | unfold Curtain.size;omega

theorem ready (s : State p (q::rs) x) :
    Ready x q.threshold q.word (Siren.width rs) (chain p rs) := s

theorem state (s : Restart.Matches x (chain p rs) (Siren.width rs)) : State p rs x := by
  cases rs with
  | nil => exact Siren.activate s
  | cons _ _ => exact s

theorem advance (s : State p (q::rs) x) :
    State p rs (run x (period q rs)) := state (ready s).restart

def machine (p : Nat) : Simulation List.tail done detector where
  Rel := State p
  finish := by
    intro rs x s d
    cases rs with
    | nil => exact d.elim
    | cons q rs => exact ⟨_,(ready s).high.hit d⟩
  advance := by
    intro rs x s d
    cases rs with
    | nil => exact ⟨14,by decide,Active.reset s,fun i _ => Active.silent s i⟩
    | cons q rs =>
      have h : q.threshold≤q.word.count true := Nat.le_of_not_lt d
      exact ⟨_,by unfold period delay time Curtain.budget;omega,advance s,
        fun _ ht => (ready s).hold h (valid p rs) ht⟩

theorem detects (s : State p rs x) : detector.eventually x ↔ ∃ a∈rs, a.reports :=
  ((machine p).correct s).symm.trans (Curtain.source _)

theorem finished (s : State p rs x) : Active p (run x (duration rs)) := by
  induction rs generalizing x with
  | nil => exact s
  | cons a rs ih =>
    rw [duration,run_add]
    exact ih (advance s)

def elapsed (us rs : List Query) := duration (us++rs)-duration rs

theorem durationGE (us rs : List Query) : duration rs≤duration (us++rs) := by
  induction us with
  | nil => exact Nat.le_refl _
  | cons q us ih => rw [List.cons_append,duration];omega

theorem arrived {us : List Query} (s : State p (us++rs) x) :
    State p rs (run x (elapsed us rs)) := by
  induction us generalizing x with
  | nil => simpa only [elapsed,List.nil_append,Nat.sub_self,run] using s
  | cons a us ih =>
    have z := ih (advance s)
    have := durationGE us rs
    rwa [←run_add,show period a (us++rs)+elapsed us rs=elapsed (a::us) rs by
      unfold elapsed;rw [List.cons_append,duration];omega] at z

theorem window {us : List Query} (s : State p (us++q::rs) x) :
    (∃ t, t<period q rs ∧ detector.fires (run x (elapsed us (q::rs)+t))) ↔ q.reports := by
  simp only [run_add]
  exact (ready (arrived s)).window (valid p rs)

theorem reading {us : List Query} (s : State p (us++q::rs) x)
    (h : q.threshold≤q.word.count true+1) (t : Nat) (l : t<period q rs) :
    detector.fires (run x (elapsed us (q::rs)+t)) ↔
      q.reports ∧ t+170=time q.threshold q.word.length := by
  rw [run_add]
  exact (ready (arrived s)).exact (valid p rs) (long rs) h l

end Rule30.HiddenTile.Sweep
