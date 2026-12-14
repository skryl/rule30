import Rule30.ForwardRoutesEdit

/-!
The same four adjacent ones give a pulse on every panel. Determine
its exact return interval and all programmable delays. These are
observations at the route dates, not an exclusion of 1111 elsewhere.
-/
namespace Rule30.ForwardRoutes
open ForwardReach

def ones : Cells := ⟨true,true,true,true⟩
def Board.target (b : Board) : Cells := ⟨false,true,b.scheme.swap,!b.scheme.swap⟩

theorem Board.matching (b : Board) (v : Cells) :
    b.scheme.select v = ones ↔ v=b.target := by
  unfold Plan.select ones target
  rcases v with ⟨a,d,c,e⟩
  cases b.scheme.swap <;> cases a <;> cases d <;> cases c <;> cases e <;> decide

theorem Board.sum (b : Board) (v : Cells) (t u : Nat) :
    b.advance v (t+u) = b.advance (b.advance v t) u := by
  induction u with
  | zero => rfl
  | succ u ih => rw [Nat.add_succ,advance,ih,advance]

theorem Board.two (b : Board) (v : Cells) :
    (b.advance v 2).a=v.a ∧ (b.advance v 2).b=v.b := by
  exact ⟨Bool.not_not _,Bool.not_not _⟩

theorem Board.four (b : Board) (v : Cells) :
    (b.advance v 4).a=v.a ∧ (b.advance v 4).b=v.b ∧ (b.advance v 4).c=v.c := by
  obtain ⟨x,y⟩ := b.two v
  let f := fun w : Cells => w.c ^^ (b.next w).c
  have p : ∀ w u : Cells, w.a=u.a → w.b=u.b → f w=f u := by
    intro w u h e
    simp [f,next,update,upC,h,e,Bool.xor_assoc]
  have q := p _ _ x y
  have r := p (b.advance v 3) (b.next v) (congrArg (!·) x) (congrArg (!·) y)
  change ((b.advance v 2).c ^^ (b.advance v 3).c) = (v.c ^^ (b.advance v 1).c) at q
  change ((b.advance v 3).c ^^ (b.advance v 4).c) =
    ((b.advance v 1).c ^^ (b.advance v 2).c) at r
  have w := b.two (b.advance v 2)
  refine ⟨w.1.trans x,w.2.trans y,?_⟩
  exact (show ∀ a b c d e : Bool, (c ^^ d)=(a ^^ b) → (d ^^ e)=(b ^^ c) → e=a by decide)
    _ _ _ _ _ q r

theorem Board.high (b : Board) (u v : Cells)
    (a : u.a=v.a) (m : u.b=v.b) (c : u.c=v.c) (k : Nat) :
    let p := b.advance u k
    let q := b.advance v k
    p.a=q.a ∧ p.b=q.b ∧ p.c=q.c ∧ (p.d ^^ q.d)=(u.d ^^ v.d) := by
  induction k with
  | zero => exact ⟨a,m,c,rfl⟩
  | succ k ih =>
    obtain ⟨i,j,l,z⟩ := ih
    simp only [advance,next,update,upC,upD,i,j,l]
    refine ⟨True.intro,True.intro,True.intro,?_⟩
    rw [←z]
    generalize (b.mode (b.advance v k).a).val.testBit 2 = d
    generalize ((b.mode (b.advance v k).a).val.testBit 3 && (b.advance v k).b) = e
    generalize ((b.mode (b.advance v k).a).val.testBit 4 && (b.advance v k).c) = f
    exact (show ∀ x y d e f : Bool,
      (x ^^ d ^^ e ^^ f ^^ (y ^^ d ^^ e ^^ f))=(x ^^ y) by decide) _ _ _ _ _

theorem Board.eight (b : Board) (v : Cells) : b.advance v 8=v := by
  obtain ⟨a,e,c⟩ := b.four v
  obtain ⟨x,y,z,t⟩ := b.high _ _ a e c 4
  have u := (show ∀ x y z : Bool, (x ^^ y)=(y ^^ z) → x=z by decide) _ _ _ t
  change Cells.mk (b.advance (b.advance v 4) 4).a (b.advance (b.advance v 4) 4).b
    (b.advance (b.advance v 4) 4).c (b.advance (b.advance v 4) 4).d = v
  rw [x,y,z,u,a,e,c]

def Board.loop (b : Board) :=
  if b.advance b.target 2 = b.target then 2
  else if b.advance b.target 4 = b.target then 4
  else 8

theorem Board.bounds (b : Board) : b.loop=2 ∨ b.loop=4 ∨ b.loop=8 := by
  unfold loop
  split
  · exact Or.inl rfl
  split
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

theorem Board.closes (b : Board) : b.advance b.target b.loop=b.target := by
  unfold loop
  split
  · assumption
  split
  · assumption
  exact b.eight _

theorem Board.first (b : Board) (k : Nat) (e : k<b.loop)
    (s : b.advance b.target k=b.target) : k=0 := by
  have r : k<8 := by have := b.bounds;omega
  have two : 2<b.loop → b.advance b.target 2≠b.target := by
    intro h p
    rw [loop,if_pos p] at h
    omega
  have four : 4<b.loop → b.advance b.target 4≠b.target := by
    intro h p
    rw [loop,if_pos p] at h
    split at h <;> omega
  rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 by omega) with
    h|h|h|h|h|h|h|h <;> subst k
  · rfl
  · exact False.elim (Bool.false_ne_true (congrArg Cells.a s).symm)
  · exact False.elim (two e s)
  · exact False.elim (Bool.false_ne_true (congrArg Cells.a s).symm)
  · exact False.elim (four e s)
  · exact False.elim (Bool.false_ne_true (congrArg Cells.a s).symm)
  · have g := b.eight b.target
    rw [show 8=6+2 by rfl,sum,s] at g
    exact False.elim (two (by omega) g)
  · exact False.elim (Bool.false_ne_true (congrArg Cells.a s).symm)

theorem Board.repeats (b : Board) (k : Nat) :
    b.advance b.target k=b.target ↔ k%b.loop=0 := by
  have u : 0<b.loop := by have := b.bounds;omega
  have multiple (n : Nat) : b.advance b.target (b.loop*n)=b.target := by
    induction n with
    | zero => rw [Nat.mul_zero,advance]
    | succ n ih => rw [Nat.mul_succ,sum,ih,b.closes]
  have r : b.advance b.target k=b.advance b.target (k%b.loop) := by
    calc
      _ = b.advance b.target (b.loop*(k/b.loop)+k%b.loop) := by
        rw [Nat.div_add_mod]
      _ = _ := by rw [sum,multiple]
  rw [r]
  exact ⟨b.first _ (Nat.mod_lt _ u),fun h => by rw [h];rfl⟩

def Board.request (b : Board) : Option Nat → Cells
  | none => ⟨false,false,false,false⟩
  | some j => b.advance b.target (b.loop-j)

def Board.valid (b : Board) (q : Option Nat) := ∀ j, q=some j → j<b.loop

theorem Board.programmed (b : Board) (q : Option Nat) (a : b.valid q) (k : Nat) :
    b.advance (b.request q) k=b.target ↔ q=some (k%b.loop) := by
  cases q with
  | none =>
    have e (j : Nat) : (b.advance (b.request none) j).a=(b.advance (b.request none) j).b := by
      induction j with
      | zero => rfl
      | succ j ih => exact congrArg (!·) ih
    have g := e k
    constructor
    · intro h
      rw [h] at g
      exact False.elim (Bool.false_ne_true g)
    · intro h;contradiction
  | some j =>
    have p := a j rfl
    rw [request,←sum,repeats,Option.some.injEq]
    rcases b.bounds with h|h|h <;> rw [h] at p ⊢ <;> omega

end Rule30.ForwardRoutes
