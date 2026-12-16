import Rule30.DoubleRelayBobbinScriptDeckTape

/-! Exact live register multiplicities under each primitive operation. Script edits do not affect any live count. -/
namespace Rule30.DoubleRelay.Bobbin.Script.Deck
open Track (Kind Controller Ready kind count sweep)
open Weave.Counter (Move Path Safe)
set_option Elab.async false

variable {Q : Type}

theorem marks_inc (d x : Axis) (r : Q) (u : Bank) :
    marks (some x) (rewrite (.inc d r) u)=
      if x=d then 2*marks (some x) u else marks (some x) u := by
  induction u with
  | nil => simp [marks,rewrite]
  | cons a u ih =>
    rw [rewrite,List.flatMap_cons,change,←rewrite,marks_append,ih,marks_cons]
    cases a with
    | bit s f t => simp [duplicate,hit,marks]
    | reg v =>
      by_cases g : v=some d
      · subst v
        by_cases e : x=d <;> simp [duplicate,hit,e,Ne.symm,marks,eq_comm] <;> omega
      by_cases e : x=d
      · subst x
        simp [duplicate,hit,g,marks] <;> omega
      by_cases l : v=some x <;> simp [duplicate,hit,g,marks,e,l] <;> omega

theorem marks_rewind (x : Axis) (r : Q) (u : Bank) :
    marks (some x) (rewrite (.rewind r) u)=marks (some x) u := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [rewrite,List.flatMap_cons,change,←rewrite,List.singleton_append,marks_cons,
      marks_cons,ih]
    cases a <;> rfl

theorem marks_dec (d x : Axis) (q : Bool) (u : Bank) :
    marks (some x) (scan (some d) q u)=
      if x=d then (marks (some x) u+(if q then 0 else 1))/2 else marks (some x) u := by
  induction u generalizing q with
  | nil => cases q <;> simp [marks,scan]
  | cons a u ih =>
    rw [scan,marks_cons,ih,marks_cons]
    cases a with
    | bit s f t => simp [sift,hit]
    | reg v =>
      by_cases g : v=some d
      · subst v
        by_cases e : x=d
        · subst x;cases q <;> simp [sift,hit] <;> omega
        cases q <;> simp [sift,hit,e,Ne.symm e] <;> omega
      by_cases e : x=d
      · subst x
        simp [sift,hit,g]
      simp [sift,hit,g,e]

theorem marks_read (x : Axis) (q b : Bool) (u : Bank) :
    marks (some x) ((scan none q u).map (adjust none b))=marks (some x) u := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih =>
    rw [scan,List.map_cons,marks_cons,ih,marks_cons]
    cases a with
    | reg v => rfl
    | bit s f t => cases s <;> rfl

theorem adjusted (d : Axis) (b : Bool) (u : Bank) :
    u.map (adjust (some d) b)=u := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [List.map_cons,ih]
    cases a with
    | reg v => rfl
    | bit s f t => cases s <;> rfl

theorem marks_repair (x d : Axis) (b : Bool) (u : Bank) :
    marks (some x) (repair (some d) b ++ u)=
      marks (some x) u + (if x=d ∧ b=true then 1 else 0) := by
  cases b <;> simp [repair,marks_cons,hit,eq_comm]

end Rule30.DoubleRelay.Bobbin.Script.Deck
