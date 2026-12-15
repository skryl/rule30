import Rule30.CompassAxleRaise

/-!
The second loop removes factors of eight until the residual Queue
launch is odd in strobe units. Simultaneously it grows a fresh read
clock. The sum of all the legs supplies exactly the next opening.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Axle

def Drop (x y : Int) (t : Nat) (a b : Int) :=
  ∃ i j, Back x 56 i ∧ Back y 8 j ∧ t=i+j ∧ a=move 0 7 i ∧ b=move 0 64 j

def Finish (P : Nat) (x y : Int) (t : Nat) (a : Int) :=
  ∃ i j, Back x 49 i ∧ Back y 392 j ∧ t=i+j+7*P ∧ a=move 0 64 j

inductive Lower (P : Nat) : Int → Int → Nat → Int → Prop
  | done {x y t a} : ¬gate P 196 x → Finish P x y t a → Lower P x y t a
  | more {x y t a b u c} : gate P 196 x → Drop x y t a b →
      Lower P a b u c → Lower P x y (t+u) c

variable {x y a b c e : Int} {P F V t u : Nat}

theorem Drop.unique (f : Drop x y t a b) (g : Drop x y u c e) :
    t=u ∧ a=c ∧ b=e := by
  obtain ⟨_,_,h,i,rfl,rfl,rfl⟩ := f
  obtain ⟨_,_,h',i',rfl,rfl,rfl⟩ := g
  obtain rfl := h.unique h'
  obtain rfl := i.unique i'
  exact ⟨rfl,rfl,rfl⟩

theorem Finish.unique (f : Finish P x y t a) (g : Finish P x y u c) :
    t=u ∧ a=c := by
  obtain ⟨_,_,h,i,rfl,rfl⟩ := f
  obtain ⟨_,_,h',i',rfl,rfl⟩ := g
  obtain rfl := h.unique h'
  obtain rfl := i.unique i'
  exact ⟨rfl,rfl⟩

theorem Lower.unique (f : Lower P x y t a) (g : Lower P x y u c) :
    t=u ∧ a=c := by
  induction f generalizing u c with
  | done n h =>
    cases g with
    | done _ i => exact h.unique i
    | more h => exact False.elim (n h)
  | more h i _ ih =>
    cases g with
    | done n => exact False.elim (n h)
    | more _ j k =>
      obtain ⟨rfl,rfl,rfl⟩ := i.unique j
      obtain ⟨rfl,rfl⟩ := ih k
      exact ⟨rfl,rfl⟩

theorem drop (F V : Nat) :
    Drop (large (8*F)) (small V) (28*F+49*V) (large F) (small (8*V)) := by
  refine ⟨28*F,49*V,back (by decide) ?_,back (by decide) ?_,rfl,?_,?_⟩ <;>
    simp only [move,large,small] <;> omega

theorem finish (P F V : Nat) :
    Finish P (large F) (small V) (4*F+V+7*P) (64*↑V) := by
  refine ⟨4*F,V,back (by decide) ?_,back (by decide) rfl,rfl,?_⟩ <;>
    simp only [move,large] <;> omega

theorem lower (p : 0<P) {q : Nat} (h : q%2=1) (m V : Nat) :
    let F := 8^m*(q*P)
    ∃ t, Lower P (large F) (small V) t (64*↑(8^m*V)) ∧
      t+7*V=4*F+8*(8^m*V)+7*P := by
  dsimp only
  induction m generalizing V with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul]
    exact ⟨_,.done (odd p (by decide) h) (finish ..),by omega⟩
  | succ m ih =>
    obtain ⟨t,f,e⟩ := ih (8*V)
    rw [Nat.pow_succ',Nat.mul_assoc 8 _ (q*P),Nat.mul_comm 8 (8^m),Nat.mul_assoc _ 8 V]
    have k : gate P 196 (large (8*(8^m*(q*P)))) := by
      rw [←Nat.mul_assoc (8^m)]
      exact bigEven ..
    exact ⟨_,.more k (drop ..) f,by omega⟩

end Rule30.Rotor.Front.Pair.Compass.Axle
