import Rule30.BobbinLogicReturnCyclerTwinWindow

/-! A common finite bound for monotone tests on finite observations,
including observations of stacks padded with blanks. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Duo
open Energy (mass)
set_option Elab.async false

def Uniform {α : Type} (r : α → α → Prop) :=
  (∀x, r x x) ∧
  ∀P : α → Nat → Prop, (∀x i j, i≤j → P x i → P x j) →
    (∀x y i, r x y → P x i → P y i) →
    (∀x, ∃i, P x i) → ∃i, ∀x, P x i

theorem bitUniform : Uniform (α:=Bool) Eq := by
  refine ⟨fun _ => rfl,?_⟩
  intro P mono _ one
  obtain ⟨n,a⟩ := one false
  obtain ⟨m,b⟩ := one true
  refine ⟨n+m,?_⟩
  intro x
  cases x
  · exact mono _ n _ (by omega) a
  · exact mono _ m _ (by omega) b

theorem finUniform (n : Nat) : Uniform (α:=Fin n) Eq := by
  induction n with
  | zero => exact ⟨fun _ => rfl,fun _ _ _ _ => ⟨0,fun i => i.elim0⟩⟩
  | succ n ih =>
    refine ⟨fun _ => rfl,?_⟩
    intro P mono _ one
    obtain ⟨a,h⟩ := one 0
    obtain ⟨b,j⟩ := ih.2 (fun i => P i.succ) (fun i => mono _) (by
      intro i j k e;rw [e];exact id) (fun i => one _)
    refine ⟨a+b,?_⟩
    intro i
    cases i using Fin.cases
    · exact mono _ a _ (by omega) h
    · exact mono _ b _ (by omega) (j _)

theorem Uniform.prod {α β : Type} {r : α → α → Prop} {s : β → β → Prop}
    (a : Uniform r) (b : Uniform s) :
    Uniform (fun x y : α × β => r x.1 y.1 ∧ s x.2 y.2) := by
  refine ⟨fun x => ⟨a.1 _,b.1 _⟩,?_⟩
  intro P mono same one
  have e (x : α) : ∃i, ∀y : β, P (x,y) i :=
    b.2 (fun y => P (x,y)) (fun y => mono _) (fun y z i j => same _ _ i ⟨a.1 x,j⟩)
      (fun y => one _)
  obtain ⟨i,k⟩ := a.2 (fun x i => ∀y, P (x,y) i) (fun x i j h v y => mono _ i j h (v y))
    (fun x z i h v y => same _ _ i ⟨h,b.1 y⟩ (v y)) e
  exact ⟨i,fun x => k x.1 x.2⟩

theorem stackUniform (n : Nat) : Uniform (Share n) := by
  induction n with
  | zero =>
    refine ⟨fun _ => trivial,?_⟩
    intro P _ same one
    obtain ⟨i,h⟩ := one []
    exact ⟨i,fun x => same _ _ _ trivial h⟩
  | succ n ih =>
    refine ⟨fun x => ⟨rfl,ih.1 _⟩,?_⟩
    intro P mono same one
    obtain ⟨i,j⟩ := (bitUniform.prod ih).2 (fun x => P (x.1::x.2)) (fun x => mono _)
      (fun x y i h => same _ _ i ⟨h.1,h.2⟩) (fun x => one _)
    exact ⟨i,fun x => same (x.headD false::x.tail) x i ⟨rfl,ih.1 _⟩ (j (x.headD false,x.tail))⟩

theorem height {m : Nat} (h : 2≤m) (n : Nat) : n < m^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e := Nat.mul_le_mul_left (m^n) h
    rw [Nat.pow_succ]
    omega

theorem radius {n m : Nat} (u : Program (Fin n)) (h : 2≤m) : ∃B, Small u m B := by
  let f := fun x : (Fin n × Bool) × Bool => mass (unitAt (u.layout x.1.1 x.1.2) x.2)
  have c := ((finUniform n).prod bitUniform).prod bitUniform
  obtain ⟨B,e⟩ := c.2 (fun x i => f x<m^i)
    (fun x i j l b => Nat.lt_of_lt_of_le b (Nat.pow_le_pow_right (by omega) l)) (by
      intro x y i a
      unfold f
      rw [a.1.1,a.1.2,a.2]
      exact id) (fun x => ⟨f x,height h _⟩)
  exact ⟨B,fun s b w => e ((s,b),w)⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Duo
