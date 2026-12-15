import Rule30.ForwardLoomEmptySource

/-! An odd starting slot always drains. A 11 pair either survives
at slot one or becomes a 00 pair at slot three. Consecutive 11
pairs cannot both survive. -/
namespace Rule30.ForwardLoom.PairRead.Empty

def Odd (p : Phase) := p=1 ∨ p=3

def finish (p : Phase) : Word → Phase
  | [] => p
  | _::w => finish (p+2) w

def produced (p : Phase) : Word → Word
  | [] => []
  | false::w => produced (p+2) w
  | true::w => decide (p=1)::produced (p+2) w

def score : Word → Nat
  | [] => 0
  | false::w => score w+1
  | true::w => score w+2

theorem turn {p : Phase} (h : Odd p) : Odd (p+2) := by
  rcases h with rfl|rfl
  · exact Or.inr rfl
  exact Or.inl rfl

theorem complete (p : Phase) (h : Odd p) (w : Word) : Odd (finish p w) := by
  induction w generalizing p with
  | nil => exact h
  | cons b w ih => exact ih _ (turn h)

theorem oddPair (p : Phase) (h : Odd p) (b : Bool) (w : Word) :
    stops p (pair b++w) ↔
      stops (p+2) (w++if b then pair (decide (p=1)) else []) := by
  rcases h with rfl|rfl <;> cases b <;>
    simp only [pair,List.cons_append,List.nil_append,pop] <;>
    simp [Plan.Target.emit,goal,prog,show (3:Fin 4).val=3 by decide,
      show (2:Fin 4).val=2 by decide] <;> rfl

theorem oddPass (p : Phase) (h : Odd p) (w z : Word) :
    stops p (expand w++z) ↔ stops (finish p w) (z++expand (produced p w)) := by
  induction w generalizing p z with
  | nil => simp [expand,finish,produced]
  | cons b w ih =>
    rw [expand,List.flatMap_cons,List.append_assoc,oddPair _ h _,List.append_assoc]
    rw [show w.flatMap pair=expand w from rfl,ih _ (turn h),finish]
    cases b <;> simp [produced,expand,List.append_assoc]

theorem smaller (p : Phase) (h : Odd p) (w : Word) :
    score (produced p w)≤score w := by
  induction w generalizing p with
  | nil => exact Nat.le_refl _
  | cons b w ih =>
    have a := ih _ (turn h)
    cases b <;> rcases h with rfl|rfl <;>
      simp [produced,score] at a ⊢ <;> omega

theorem shrinks (p : Phase) (h : Odd p) (b : Bool) (w : Word)
    (e : ¬(p=1 ∧ b=true ∧ w=[])) :
    score (produced p (b::w))<score (b::w) := by
  have a := smaller _ (turn h) w
  rcases h with rfl|rfl <;> cases b <;> simp [produced,score] at a ⊢ <;> try omega
  cases w with
  | nil => exact False.elim (e ⟨rfl,rfl,rfl⟩)
  | cons c w =>
    have d := smaller _ (turn (turn (show Odd 1 from Or.inl rfl))) w
    cases c <;> simp [produced,score] at d ⊢ <;> omega

theorem drains (p : Phase) (h : Odd p) (w : Word) : stops p (expand w) := by
  induction k : score w using Nat.strongRecOn generalizing p w with
  | ind k ih =>
    cases w with
    | nil => exact blank p
    | cons b w =>
      have a := oddPass p h (b::w) []
      rw [List.append_nil,List.nil_append] at a
      apply a.mpr
      by_cases e : p=1 ∧ b=true ∧ w=[]
      · rcases e with ⟨rfl,rfl,rfl⟩
        change stops 3 (pair true++[])
        rw [oddPair _ (Or.inr rfl),List.nil_append,if_pos rfl,
          show decide ((3:Phase)=1)=false by decide]
        rw [show (3:Phase)+2=1 by decide,show pair false=pair false++[] from rfl,oddPair _ (Or.inl rfl)]
        exact blank _
      exact ih (score (produced p (b::w))) (by rw [←k];exact shrinks p h b w e) _
        (complete p h _) _ rfl

end Rule30.ForwardLoom.PairRead.Empty
