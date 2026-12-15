import Rule30.TwoColumnRouteDrain

/-!
If the other instruction increments X, its visit must go straight
back to q. A positive decrement followed by that visit would recreate
the same state. A zero branch through it can occur only right before
a positive halt exit.
-/
namespace Rule30.Two.Column.Path.Route
open Ray (Table Label State)
variable {m : Nat} {p : Table m} {q r n z j : Label m} {s : State m} {h : Nat}

theorem ends (a : Route p q r s h) (u : stopped p (step p s)) : h=0 := by
  cases h with
  | zero => rfl
  | succ => exact False.elim (a.after.running u)

theorem inc (a : Route p q r s (h+1)) (e : s.pc=r) (g : p r=.incX j) : j=q := by
  have t := a.exitR e (fun v l => by simp [step,l,e,g])
  simpa [step,e,g] using t

theorem detour (a : Route p q r s (h+2)) (d : p q=.decX n z)
    (g : p r=.incX j) (e : s.pc=q) (v : (step p s).pc=r) :
    s.x=0 ∧ h=0 ∧ n≠q := by
  have f := a.after.inc v g
  subst j
  have u : step p (step p s)=⟨q,(step p s).x+1,(step p s).y⟩ := by rw [step,v,g]
  have l : s.x=0 := by
    by_cases b : s.x=0
    · exact b
    apply False.elim
    apply a.twice
    rw [u]
    simp only [step,e,d,if_neg b,Nat.sub_add_cancel (Nat.pos_of_ne_zero b)]
    rw [← e]
  have er : z=r := by simpa [step,e,d,l] using v
  have k : p n=.halt := by
    have t := a.final
    unfold stopped at t
    simp only [step,a.last,d] at t
    split at t
    · rw [er] at t
      simp [g] at t
    exact t
  refine ⟨l,a.after.after.ends ?_,?_⟩
  · rw [u]
    simp [stopped,step,e,d,k]
  intro b
  rw [b,d] at k
  contradiction

theorem home (a : Route p q r s h) (d : p q=.decX n z)
    (g : p r=.incX j) (e : s.pc=q) :
    h≤s.x ∨ s.x=0 ∧ h=2 ∧ n≠q := by
  induction h generalizing s with
  | zero => exact Or.inl (Nat.zero_le _)
  | succ h ih =>
    rcases a.after.here with v|v
    · have b : s.x≠0 := by
        intro l
        have k : z=q := by simpa [step,e,d,l] using v
        apply a.changes
        simp only [step,e,d,if_pos l,k]
        rw [← e]
      have k : n=q := by simpa [step,e,d,b] using v
      have w := (ih a.after v).resolve_right (fun u => u.2.2 k)
      have l : (step p s).x<s.x := by
        simp only [step,e,d,if_neg b]
        exact Nat.sub_lt (Nat.pos_of_ne_zero b) (by decide)
      exact Or.inl (by omega)
    cases h with
    | zero => have := a.after.leaves v;omega
    | succ h =>
      obtain ⟨l,u,t⟩ := a.detour d g e v
      exact Or.inr ⟨l,by omega,t⟩

theorem refill (a : Route p q r s h) (d : p q=.decX n z)
    (g : p r=.incX j) : h≤s.x+2 := by
  rcases a.here with e|e
  · rcases a.home d g e with v|⟨_,v,_⟩ <;> omega
  cases h with
  | zero => omega
  | succ h =>
    have f := a.inc e g
    have k := a.after.home d g (by simp [step,e,g,f])
    simp only [step,e,g] at k
    rcases k with l|⟨l,_⟩ <;> omega

end Rule30.Two.Column.Path.Route
