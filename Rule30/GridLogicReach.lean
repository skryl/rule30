import Rule30.GridLogicSource

/-!
A local intervention four ticks before the final output can travel
by several routes. Its effects sometimes cancel. If both two-tick
links are active, changing at most one fresh digit always suffices
to obtain a response to that earlier intervention.
-/
namespace Rule30.Grid.Logic
open DelayWord (replace)

def span (u v a b c : Bool) := if b || c then a ^^ (u ^^ !v) else u

theorem span_eq (x : Row) (i : Int) : run x 2 i=
    span (x (i-2)) (x (i-1)) (x i) (x (i+1)) (x (i+2)) := by
  change ((x (i-1-1) ^^ (x (i-1) || x (i-1+1))) ^^
    ((x (i-1) ^^ (x i || x (i+1))) ||
     (x (i+1-1) ^^ (x (i+1) || x (i+1+1)))))=_
  rw [show i-1-1=i-2 by omega,show i-1+1=i by omega,show i+1-1=i by omega,
    show i+1+1=i+2 by omega]
  exact (show ∀ a b c d e : Bool,
    ((a ^^ (b || c)) ^^ ((b ^^ (c || d)) || (c ^^ (d || e))))=span a b c d e
    by decide) _ _ _ _ _

def four (u v b a c d e f g : Bool) :=
  span (span u v b a c) (span v b a c d) (span b a c d e)
    (span a c d e f) (span c d e f g)

def response (a c d e f g v b : Bool) :=
  four false v b a c d e f g ^^ four false v b a (!c) d e f g

def reaches (x : Row) : Prop := run (replace x 1 (!x 1)) 4 1= !run x 4 1

theorem four_eq (x : Row) :
    run x 4 1=four (x (-3)) (x (-2)) (x (-1)) (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
  change run (run x 2) 2 1=_
  rw [span_eq,span_eq,span_eq,span_eq,span_eq,span_eq]
  rfl

set_option maxHeartbeats 2000000

theorem response_eq (x : Row) : reaches x ↔
    response (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x (-2)) (x (-1))=true := by
  rw [reaches,four_eq,four_eq]
  simp only [replace,if_pos rfl,if_neg (show (-3:Int)≠1 by decide),
    if_neg (show (-2:Int)≠1 by decide),if_neg (show (-1:Int)≠1 by decide),
    if_neg (show (0:Int)≠1 by decide),if_neg (show (2:Int)≠1 by decide),
    if_neg (show (3:Int)≠1 by decide),if_neg (show (4:Int)≠1 by decide),
    if_neg (show (5:Int)≠1 by decide)]
  exact (show ∀ u v b a c d e f g : Bool,
    four u v b a (!c) d e f g= !four u v b a c d e f g ↔
      response a c d e f g v b=true by decide +kernel) _ _ _ _ _ _ _ _ _

def routes (p : Bool → Bool → Bool) : Prop :=
  (∀ v b,p v b=true ∨ p (!v) b=true) ∨
    (∀ v b t,p v b=true ∨ p t (!b)=true)

theorem route_table : ∀ a c d e f g : Bool,
    (d || e)=true → (span a c d e f || span c d e f g)=true →
      routes (response a c d e f g) := by
  unfold routes
  decide +kernel

def successful (x y z v : Row) : Prop :=
  ((reaches x ∨ reaches z) ∧ (reaches y ∨ reaches v)) ∨
    ((reaches x ∨ reaches y) ∧ (reaches z ∨ reaches v))

theorem options {x y z v : Row} (a : Rightmost x y (-1))
    (b : Rightmost x z (-2)) (c : Rightmost y v (-2))
    (g : awake x=true) (h : awake (run x 2)=true) : successful x y z v := by
  have e : (span (x 0) (x 1) (x 2) (x 3) (x 4) ||
      span (x 1) (x 2) (x 3) (x 4) (x 5))=true := by
    rw [awake,span_eq,span_eq] at h
    exact h
  have q := route_table _ _ _ _ _ _ g e
  have opposite : ∀ a b : Bool,a≠b → b= !a := by decide
  have A := opposite _ _ a.1
  have B := opposite _ _ b.1
  have C := opposite _ _ c.1
  unfold successful
  simp only [response_eq,A,B,C,←b.2 _ (by decide : (-2:Int)< -1),
    ←c.2 _ (by decide : (-2:Int)< -1)]
  have r (i : Int) (l : 0≤i) : y i=x i := (a.2 _ (by omega)).symm
  have t (i : Int) (l : 0≤i) : z i=x i := (b.2 _ (by omega)).symm
  have u (i : Int) (l : 0≤i) : v i=x i := (c.2 _ (by omega)).symm.trans (r i l)
  simp (disch := decide) only [r,t,u,A]
  rcases q with q|q
  · exact Or.inl ⟨q _ _,q _ _⟩
  exact Or.inr ⟨q _ _ _,q _ _ _⟩

end Rule30.Grid.Logic
