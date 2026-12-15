import Rule30.TwoColumnRouteBudget

/-! A tested operand that cannot be replenished before the last visit. -/
namespace Rule30.Two.Column.Path.Route
open Ray (Table Label State)
variable {m : Nat} {p : Table m} {q r n z : Label m} {s : State m} {h : Nat}

private theorem noGain (g : ∀ i, p r≠.incX i) (e : s.pc=r) :
    (step p s).x≤s.x := by
  cases a : p r with
  | incX u => exact False.elim (g _ a)
  | _ => simp [step,e,a] <;> split <;> simp

theorem decreasing (a : Route p q r s h) (d : p q=.decX n z)
    (g : ∀ i, p r≠.incX i) : (stateAt p s h).x≤s.x := by
  induction h generalizing s with
  | zero => exact Nat.le_refl _
  | succ h ih =>
    apply Nat.le_trans (ih a.after)
    rcases a.here with i|i
    · exact noGain (r:=q) (by simp [d]) i
    exact noGain g i

theorem drains (a : Route p q r s (h+1)) (d : p q=.decX n z)
    (g : ∀ i, p r≠.incX i) (e : s.pc=q) : s.x≠0 := by
  intro u
  have y := a.decreasing d g
  have l : (stateAt p s (h+1)).x=0 := Nat.eq_zero_of_le_zero (u ▸ y)
  have t := a.final
  apply a.after.running
  simpa [stopped,step,a.last,e,d,u,l] using t

theorem charge (a : Route p q r s h) (d : p q=.decX n z)
    (g : ∀ i, p r≠.incX i) : h≤2*s.x+fee p r s := by
  refine a.budget Config.x ?_ (fun _ i => noGain g i)
  intro v j u e
  have x := u.drains d g e
  have l : v.x-1<v.x := Nat.sub_lt (Nat.pos_of_ne_zero x) (by decide)
  simp only [step,e,d,if_neg x]
  refine ⟨l,?_⟩
  unfold work
  cases p r <;> simp

end Rule30.Two.Column.Path.Route
