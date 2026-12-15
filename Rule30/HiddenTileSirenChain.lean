import Rule30.HiddenTileSirenEntry

/-! The same comparison machine with a new terminal state. At the
end of every passing list it runs a 14-tick cycle with a recurring
short alarm, yet the first full alarm remains exactly the original
one for every list. -/
namespace Rule30.HiddenTile.Siren
open Curtain (Query done Quiet top firstAt detector size plant time report)
open Restart (Matches gap)

def width : List Query → Nat
  | [] => 108
  | a::_ => size a.word.length

def chain (p : Nat) : List Query → Row
  | [] => endRow p
  | a::rs => plant a.threshold a.word (width rs) (chain p rs)

def duration : List Query → Nat
  | [] => 0
  | a::rs => time a.threshold a.word.length+gap (width rs)+duration rs

def State (p : Nat) (rs : List Query) (x : Row) :=
  match rs with
  | [] => Active p x
  | _::_ => Matches x (chain p rs) (width rs)

variable {p : Nat} {x : Row} {a : Query} {rs : List Query}

theorem valid (p : Nat) : ∀ rs : List Query, Quiet (chain p rs) (width rs)
  | [] => Entry.quiet p
  | a::rs => Curtain.quiet a.threshold a.word (width rs) (chain p rs)

theorem startQuery (s : State p (a::rs) x) :
    Curtain.Ready x a.threshold a.word (width rs) (chain p rs) := s

theorem state (s : Matches x (chain p rs) (width rs)) : State p rs x := by
  cases rs with
  | nil => exact activate s
  | cons _ _ => exact s

def machine (p : Nat) : Simulation List.tail done detector where
  Rel := State p
  finish := by
    intro rs x s d
    cases rs with
    | nil => exact d.elim
    | cons a rs => exact ⟨_,(startQuery s).high.hit d⟩
  advance := by
    intro rs x s d
    cases rs with
    | nil => exact ⟨14,by decide,Active.reset s,fun i _ => Active.silent s i⟩
    | cons a rs =>
      have h : a.threshold≤a.word.count true := Nat.le_of_not_lt d
      exact ⟨_,by unfold time Curtain.budget;omega,state ((startQuery s).restart h),
        fun _ ht => (startQuery s).hold h (valid p rs) ht⟩

theorem detects (s : State p rs x) :
    detector.eventually x ↔ ∃ a∈rs, a.reports :=
  ((machine p).correct s).symm.trans (Curtain.source _)

theorem waiting (s : State p rs x) (h : ∀ q∈rs, ¬q.reports) :
    Active p (run x (duration rs)) := by
  induction rs generalizing x with
  | nil => exact s
  | cons a rs ih =>
    have u : a.threshold≤a.word.count true := Nat.le_of_not_lt (h a (by simp))
    rw [duration,run_add]
    exact ih (state ((startQuery s).restart u)) (fun q l => h q (by simp [l]))

theorem rings (s : State p rs x) (h : ∀ q∈rs, ¬q.reports) (n : Nat) :
    Balance.detector.fires (run x (duration rs+n)) ↔ (p+n)%14=12 := by
  rw [run_add]
  exact (waiting s h).exact n

theorem reading (s : State p rs x) (t : Nat) :
    firstAt x t ↔ report rs=some t := by
  induction rs generalizing x t with
  | nil => exact iff_of_false (fun h => Active.silent s _ h.1) (by simp [report])
  | cons a rs ih =>
    have r := startQuery s
    rw [report]
    split
    · rename_i h
      have e := r.high.hit h
      constructor
      · rintro ⟨f,g⟩
        exact congrArg some (Nat.le_antisymm
          (Nat.le_of_not_gt fun l => r.high.early h l f) (g _ e))
      intro l
      rw [←Option.some.inj l]
      exact ⟨e,fun _ f => Nat.le_of_not_gt fun l => r.high.early h l f⟩
    rename_i h
    have u := Nat.le_of_not_lt h
    have g : State p rs (run x (time a.threshold a.word.length+gap (width rs))) :=
      state (r.restart u)
    rw [Curtain.resume (fun _ ht => r.hold u (valid p rs) ht)]
    simp only [ih g]
    cases rs with
    | nil => simp [report]
    | cons b qs =>
      rw [width,Curtain.width]
      cases report (b::qs) <;> simp [eq_comm]

end Rule30.HiddenTile.Siren
