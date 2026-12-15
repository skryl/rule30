import Rule30.CompassBellCrestPivotPortTerminal

/-!
For a sequence of nonconstant tests a lone physical input bit chooses
opposite entries through every stage. Either entry at any chosen stage
can be made decisive for the stationary alarm while changing no other
site at that stage. The terminal pair 11 instead selects two first dates.
-/
namespace Rule30.HiddenTile.Difference.Pivot.Port

def Live (cs : List Card) := ∀ c∈cs,c.first≠c.second

variable {as cs : List Card} {c : Card}

theorem Card.dual (h : c.first≠c.second) (s : Bool) : c.use (!s)=(!(c.use s)) := by
  obtain ⟨a,b⟩ := c
  change a≠b at h
  cases a <;> cases b <;> cases s <;> first | contradiction | rfl

theorem dual (h : Live cs) (s : Bool) : applyAll (!s) cs=(!(applyAll s cs)) := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    rw [applyAll,applyAll,Card.dual (h c (by simp))]
    exact ih (fun d l => h d (by simp [l])) _

theorem extend (as cs : List Card) (s : Bool) :
    applyAll s (as++cs)=applyAll (applyAll s as) cs := by
  induction as generalizing s with
  | nil => rfl
  | cons c as ih => rw [List.cons_append,applyAll,applyAll,ih]

theorem active (a b s : Bool) (as cs : List Card) :
    run (load a b s (as++cs)) (duration as.length)
      (origin (margin (as++cs).length) cs.length)=applyAll s as :=
  (initial _ _ _ _).exposed as

theorem opposite (a b s : Bool) (h : Live as) (cs : List Card) :
    let j := origin (margin (as++cs).length) cs.length
    run (load a b (!s) (as++cs)) (duration as.length) j=
      (!run (load a b s (as++cs)) (duration as.length) j) := by
  dsimp only
  rw [active,active,dual h]

theorem decision (s : Bool) (as : List Card) (c : Card) (h : Live cs) (l r : Bool) :
    (¬(detector.eventually (load false true s (as++c.flip l r::cs)) ↔
      detector.eventually (load false true s (as++c::cs)))) ↔
      (if applyAll s as then r else l)=true := by
  have z (v : Bool) : answer false true v=v := by cases v <;> rfl
  rw [eventually,eventually,z,z,extend,extend,applyAll,applyAll]
  have u := dual h (c.use (applyAll s as))
  have m : (c.flip l r).use (applyAll s as)=
      if (if applyAll s as then r else l) then !c.use (applyAll s as)
      else c.use (applyAll s as) := by
    obtain ⟨x,y⟩ := c
    cases x <;> cases y <;> cases l <;> cases r <;> cases applyAll s as <;> rfl
  rw [m]
  by_cases p : (if applyAll s as then r else l)=true
  · rw [if_pos p,u]
    cases applyAll (c.use (applyAll s as)) cs <;> simp [p]
  rw [if_neg p];simp [p]

theorem dates (s : Bool) (cs : List Card) :
    Outcome (load true true s cs) 0 true
      (date cs.length+(if applyAll s cs then 24 else 18)) := by
  have h := correct true true s cs
  cases e : applyAll s cs <;> rw [e] at h <;> exact h

end Rule30.HiddenTile.Difference.Pivot.Port
