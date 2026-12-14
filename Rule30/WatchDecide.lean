import Rule30.WatchWindow

/-!
Only the smaller rank table is needed at runtime. If the value
fails to decrease on an even pass, the original alarm is silent
forever. This check avoids running out the worst-case bound.
-/
namespace Rule30.Watched.Control.Edge.Descent.Pace

variable {n m x t : Nat}

def answer (p : Pace n) (m x : Nat) : Option Nat :=
  if x.testBit 0 then some 0
  else if _ : p.value m (pass x)<p.value m x then
    (answer p m (pass x)).map (4 + ·)
  else none
termination_by p.value m x

def Valid (s : Row) : Option Nat → Prop
  | some t => First s t
  | none => ¬alarm.eventually s

theorem next_valid {s u : Row} {k : Nat} {out : Option Nat}
    (step : Gap s k u) (ok : Valid u out) : Valid s (out.map (k + ·)) := by
  cases out with
  | none => exact fun h => ok (step.eventual.mp h)
  | some t => exact step.completes ok

variable (b : Budget m) (p : Pace n)

include b in
theorem valid (x : Nat) : Valid (state 0 x) (p.answer m x) := by
  suffices aux : ∀ k y, p.value m y=k →
      Valid (state 0 y) (p.answer m y) from aux _ _ rfl
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rintro y rfl
    rw [answer]
    cases e : y.testBit 0 with
    | true =>
      simp only [if_true]
      exact (first y 0 _).mpr ⟨0,rfl,rfl,e⟩
    | false =>
      simp only [Bool.false_eq_true,if_false]
      split
      · rename_i h
        exact next_valid (gap e) (ih _ h _ rfl)
      · rename_i no
        exact fun h => no (p.decrease m (b.shallow h) h e)

include b in
theorem silent_iff (x : Nat) :
    p.answer m x=none ↔ ¬alarm.eventually (state 0 x) := by
  have v := valid b p x
  cases eq : p.answer m x with
  | none => rw [eq] at v; exact iff_of_true rfl v
  | some t =>
    rw [eq] at v
    change First _ t at v
    exact iff_of_false (by simp) fun h => h ⟨t,v.1⟩

include b in
theorem first_iff (x t : Nat) :
    p.answer m x=some t ↔ First (state 0 x) t := by
  have h := valid b p x
  constructor
  · intro e; rw [e] at h;exact h
  intro ht
  cases e : p.answer m x with
  | none => rw [e] at h;exact False.elim (h ⟨t,ht.1⟩)
  | some u =>
    rw [e] at h
    change First _ u at h
    have a : ¬u<t := fun lt => ht.2 _ lt h.1
    have b : ¬t<u := fun lt => h.2 _ lt ht.1
    congr 1
    omega

end Rule30.Watched.Control.Edge.Descent.Pace
