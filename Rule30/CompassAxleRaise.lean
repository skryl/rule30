import Rule30.CompassAxleLeg

/-!
The first loop multiplies the nominal age by eight on each pass.
The smaller walker starts with the power of eight at the old end.
Its last odd value identifies the fixed strobe without counting passes.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Axle

def Lift (x y : Int) (t : Nat) (a b : Int) :=
  ∃ i j k, Back y 392 i ∧ Back (move x (-14) i) 7 j ∧
    Back (move 0 49 i) 49 k ∧ t=i+j+k ∧
    a=move (move 0 56 j) 112 k ∧ b=move 0 49 k

inductive Raise (P : Nat) : Int → Int → Nat → Int → Int → Prop
  | done {x y} : ¬gate P 392 y → Raise P x y 0 x y
  | more {x y t a b u c e} : gate P 392 y → Lift x y t a b →
      Raise P a b u c e → Raise P x y (t+u) c e

variable {x y a b c e : Int} {P F V t u : Nat}

theorem Lift.unique (f : Lift x y t a b) (g : Lift x y u c e) :
    t=u ∧ a=c ∧ b=e := by
  obtain ⟨_,_,_,h,i,j,rfl,rfl,rfl⟩ := f
  obtain ⟨_,_,_,h',i',j',rfl,rfl,rfl⟩ := g
  obtain rfl := h.unique h'
  obtain rfl := i.unique i'
  obtain rfl := j.unique j'
  exact ⟨rfl,rfl,rfl⟩

theorem Raise.unique (f : Raise P x y t a b) (g : Raise P x y u c e) :
    t=u ∧ a=c ∧ b=e := by
  induction f generalizing u c e with
  | done n =>
    cases g with
    | done => exact ⟨rfl,rfl,rfl⟩
    | more h => exact False.elim (n h)
  | more h i _ ih =>
    cases g with
    | done n => exact False.elim (n h)
    | more _ j k =>
      obtain ⟨rfl,rfl,rfl⟩ := i.unique j
      obtain ⟨rfl,rfl,rfl⟩ := ih k
      exact ⟨rfl,rfl,rfl⟩

theorem lift (l : 8*V≤F) : Lift (large F) (small (8*V)) (28*F) (large (8*F)) (small V) := by
  refine ⟨8*V,28*F-16*V,8*V,back (by decide) rfl,back (by decide) ?_,
    back (by decide) ?_,?_,?_,?_⟩ <;> (try simp only [move,large,small]) <;> omega

theorem raise (p : 0<P) (m : Nat) (l : 8^m*P≤F) :
    ∃ t, Raise P (large F) (small (8^m*P)) t (large (8^m*F)) (small P) ∧ 4*F+t=4*(8^m*F) := by
  induction m generalizing F with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul]
    exact ⟨0,.done (base p (by decide)),rfl⟩
  | succ m ih =>
    rw [Nat.pow_succ',Nat.mul_assoc 8 _ P] at l ⊢
    obtain ⟨t,h,j⟩ := ih (F:=8*F) (by omega)
    rw [Nat.mul_comm 8 (8^m),Nat.mul_assoc _ 8 F]
    refine ⟨_,.more (bigEven ..) (lift l) h,?_⟩
    omega

end Rule30.Rotor.Front.Pair.Compass.Axle
