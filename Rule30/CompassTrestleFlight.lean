import Rule30.CompassTrestleLocate

/-!
A rightward leg ends at the first meeting with the fixed origin.
The only information saved about recent cells is a bit. Equality
with the hand rearms that bit immediately before the current sample.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Trestle

open Ruler (frame)
open ForwardLocal (offset)

def observe (z : Bank) (l : Bool) (x : Row) (ok : Bool) :=
  (decide (z.inwards=z.hand) || ok) && !x (offset l)

def accept (z : Bank) (l : Bool) (x : Row) (ok : Bool) :=
  (decide (z.inwards=z.hand) || ok) && !(l && x (-1))

inductive Flight (e l : Bool) : Row → Bank → Bool → Nat → Row → Bank → Bool → Prop
  | hit {z : Bank} {x ok} : z.inwards=0 →
      Flight e l x z ok 0 x (turn e z) (accept z l x ok)
  | move {z : Bank} {x ok n y v t} : z.inwards≠0 →
      Flight e l (frame x 1) (east e z) (observe z l x ok) n y v t →
        Flight e l x z ok (n+1) y v t

variable {x y y' : Row} {e l ok t t' : Bool} {z v v' : Bank} {m n i h d j : Nat}

theorem Flight.unique (a : Flight e l x z ok m y v t)
    (b : Flight e l x z ok n y' v' t') : m=n ∧ y=y' ∧ v=v' ∧ t=t' := by
  induction a generalizing n y' v' t' with
  | hit a =>
    cases b with
    | hit => exact ⟨rfl,rfl,rfl,rfl⟩
    | move u _ => exact False.elim (u a)
  | move f _ ih =>
    cases b with
    | hit u => exact False.elim (f u)
    | move _ b =>
      obtain ⟨rfl,rfl,rfl,rfl⟩ := ih b
      exact ⟨rfl,rfl,rfl,rfl⟩

def Recent (l : Bool) (x : Row) (m h i : Nat) :=
  ∀ u, m-h≤u → u<i → frame x u (offset l)=false

def Clear (l : Bool) (x : Row) (m h : Nat) :=
  ∀ u, m-h≤u → u<m+l.toNat → frame x u (offset l)=false

private theorem keep (q : h≤m) (a : z.inwards=(m:Int)-i) (b : z.hand=h)
    (u : ok=true ↔ m-h<i ∧ Recent l x m h i) :
    observe z l (frame x i) ok=true ↔ m-h<i+1 ∧ Recent l x m h (i+1) := by
  simp only [observe,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    Bool.not_eq_true',a,b,u]
  constructor
  · rintro ⟨g,k⟩
    refine ⟨by rcases g with g|⟨g,_⟩ <;> omega,?_⟩
    intro t c r
    by_cases w : t=i
    · rw [w];exact k
    rcases g with g|⟨_,g⟩
    · omega
    exact g t c (by omega)
  rintro ⟨g,k⟩
  refine ⟨?_,k i (by omega) (by omega)⟩
  by_cases v : m-h=i
  · exact .inl (by omega)
  exact .inr ⟨by omega,fun t b r => k t b (by omega)⟩

private theorem land (q : h≤m) (a : z.inwards=0) (b : z.hand=h)
    (u : ok=true ↔ m-h<m ∧ Recent l x m h m) :
    accept z l (frame x m) ok=true ↔ Clear l x m h := by
  simp only [accept,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    Bool.not_eq_true',Bool.and_eq_false_imp,a,b,u]
  constructor
  · rintro ⟨g,k⟩
    intro t c r
    by_cases w : t=m
    · subst t
      cases l
      · simp at r
      exact k rfl
    rcases g with g|⟨_,g⟩
    · cases l <;> simp at r <;> omega
    exact g t c (by cases l <;> simp at r <;> omega)
  intro g
  constructor
  · by_cases v : h=0
    · exact .inl (by omega)
    exact .inr ⟨by omega,fun t b r => g t b (by omega)⟩
  intro y
  subst l
  exact g m (by omega) (by simp)


private theorem tailFlight (e l : Bool) (x : Row) (q : h≤period d j)
    (a : i≤period d j)
    (b : ok=true ↔ period d j-h<i ∧ Recent l x (period d j) h i) :
    ∃ t, Flight e l (frame x i) (stride e (home d j h) i) ok (period d j-i)
      (frame x (period d j)) (home d (raise e j) h) t ∧
      (t=true ↔ Clear l x (period d j) h) := by
  induction w : period d j-i generalizing i ok with
  | zero =>
    rw [show i=period d j by omega] at b ⊢
    have f : (stride e (home d j h) (period d j)).inwards=0 := by simp [stride,home]
    refine ⟨_,?_,land q f rfl b⟩
    rw [←exchange]
    exact .hit f
  | succ k ih =>
    obtain ⟨t,r,s⟩ := ih (i:=i+1) (by omega)
      (keep (z:=stride e (home d j h) i) q rfl rfl b) (by omega)
    refine ⟨t,.move (by simp [stride,home];omega) ?_,s⟩
    rwa [tick,Ruler.add] at r

theorem flight (e l : Bool) (x : Row) (q : h≤period d j) :
    ∃ t, Flight e l x (home d j h) false (period d j)
      (frame x (period d j)) (home d (raise e j) h) t ∧
      (t=true ↔ Clear l x (period d j) h) := by
  have u := tailFlight (ok:=false) e l x q (Nat.zero_le _) (by simp)
  rwa [rest,Ruler.origin,Nat.sub_zero] at u

end Rule30.Rotor.Front.Pair.Compass.Trestle
