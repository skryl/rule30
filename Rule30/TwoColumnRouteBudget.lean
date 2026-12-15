import Rule30.TwoColumnRoute

/-!
The final label is charged twice the operand it must consume.
The other label gets its own possibly different operand and
one extra tick to take a zero exit or to perform an increment.
-/
namespace Rule30.Two.Column.Path.Route
open Ray (Table Label State)
variable {m : Nat} {p : Table m} {q r : Label m} {s : State m} {h : Nat}

def work (p : Table m) (r : Label m) (s : State m) :=
  match p r with
  | .decX _ _ => s.x
  | .decY _ _ => s.y
  | _ => 0

def fee (p : Table m) (r : Label m) (s : State m) :=
  work p r s + if s.pc=r then 1 else 0

theorem small (p : Table m) (r : Label m) (s : State m) : fee p r s≤max s.x s.y+1 := by
  unfold fee work
  by_cases u : s.pc=r <;> cases e : p r <;> simp [u] <;> omega

theorem paid (a : Route p q r s (h+1)) (i : s.pc=r) :
    fee p r (step p s)<fee p r s := by
  have d := a.separate
  have t := a.changes
  cases e : p r with
  | incX n =>
    have g := a.exitR i (fun v l => by simp [step,l,i,e])
    simp [fee,g,d,work,e,i]
  | incY n =>
    have g := a.exitR i (fun v l => by simp [step,l,i,e])
    simp [fee,g,d,work,e,i]
  | halt => exact False.elim (a.running (by simp [stopped,i,e]))
  | decX n z =>
    by_cases b : s.x=0
    · have g : z≠r := fun f => t (by simp only [step,i,e,if_pos b,f];rw [← i])
      simp [fee,work,step,i,e,b,g]
    have pay : s.x-1<s.x := Nat.sub_lt (by omega) (by decide)
    simp [fee,work,step,i,e,b]
    by_cases u : n=r <;> simp [u] <;> omega
  | decY n z =>
    by_cases b : s.y=0
    · have g : z≠r := fun f => t (by simp only [step,i,e,if_pos b,f];rw [← i])
      simp [fee,work,step,i,e,b,g]
    have pay : s.y-1<s.y := Nat.sub_lt (by omega) (by decide)
    simp [fee,work,step,i,e,b]
    by_cases u : n=r <;> simp [u] <;> omega

theorem budget (a : Route p q r s h) (f : State m → Nat)
    (debit : ∀ v j, Route p q r v (j+1) → v.pc=q →
      f (step p v)<f v ∧ work p r (step p v)≤work p r v)
    (other : ∀ v, v.pc=r → f (step p v)≤f v) :
    h≤2*f s + fee p r s := by
  induction h generalizing s with
  | zero => omega
  | succ h ih =>
    have t := ih a.after
    rcases a.here with u|u
    · have e := debit s h a u
      unfold fee at *
      split at t <;> split <;> omega
    have e := a.paid u
    have g := other s u
    omega

theorem jumps (a : Route p q r s h)
    (e : ∀ v w : State m, v.pc=q → w.pc=q → (step p v).pc=(step p w).pc) :
    h≤max s.x s.y+1 := by
  have g := a.budget (fun _ => 0) (by
    intro v j t i
    have f := t.final
    exact False.elim (t.after.running (by
      unfold stopped at *
      rw [e v _ i t.last,f]))) (fun _ _ => Nat.le_refl _)
  have := small p r s
  simp at g
  omega

end Rule30.Two.Column.Path.Route
