import Rule30.CompassQueueFlareGrowthWindow

/-! The divisibility argument needs at most one more than the
binary logarithm of the initial A count many quiet generations.
Allowing each packet to double gives a quadratic step bound. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Growth.Classify
open Pulse (Word)

def fuel : Nat → Nat → Nat
  | 0,_ => 6
  | k+1,n => 6*n+fuel k (2*n)

theorem six (k n : Nat) : 6≤fuel k n := by
  induction k generalizing n with
  | zero => exact Nat.le_refl _
  | succ k ih => rw [fuel];have h := ih (2*n);omega

theorem childrenLength (r : Bool) (u : Word) : (children r u).length≤2*u.length := by
  induction u generalizing r with
  | nil => simp [children]
  | cons a u ih =>
    rw [children,List.length_append,List.length_cons]
    have s : (spawn r a).length≤2 := by cases r <;> cases a <;> decide
    have p := ih (r ^^ a)
    omega

theorem atMost (u : Word) : count u≤u.length := by
  induction u with
  | nil => exact Nat.le_refl _
  | cons a u ih => cases a <;> simp [count,Bool.toNat] <;> omega

theorem many (r : Bool) (v : Word) (k n : Nat) (l : (false::v).length≤n)
    (h : Window r (false::v) (fuel k n)) : r=false ∧ 2^k∣count (false::v) := by
  induction k generalizing r n v with
  | zero =>
    have g := (readEven r false v 0 h).1
    exact ⟨g.resolve_right (by decide),by simp⟩
  | succ k ih =>
    have a : Window r (false::v) (6+0) := Safe.limit h (six ..)
    have e := (readEven r false v 0 a).1.resolve_right (by decide)
    subst r
    rw [fuel] at h
    have g := traverse false (false::v) [] (fuel k (2*n)) (by
      rw [List.append_nil]
      exact Safe.limit h (by omega))
    rw [List.nil_append] at g
    have f := ratio false (false::v)
    have s : children false (false::v)=false::children false v := rfl
    have d := childrenLength false (false::v)
    rw [s] at g d
    obtain ⟨p,j,e⟩ := ih _ _ (2*n) (by omega) g
    rw [p,s] at f
    refine ⟨rfl,cancel _ _ ?_⟩
    exact ⟨j,by rw [Nat.pow_succ',Nat.mul_assoc,←e];omega⟩

def passes (n : Nat) := (2*n).log2+2

theorem evenEnough (r : Bool) (v : Word) (n : Nat) (l : v.length≤n)
    (h : Window r v (fuel (passes n) n)) : Even r v := by
  by_cases b : false∈v
  · obtain ⟨u,z,rfl⟩ := List.append_of_mem b
    let k := (2*n).log2+1
    rw [passes,fuel] at h
    rw [List.length_append,List.length_cons] at l
    have g := traverse r u (false::z) (fuel k (2*n)) (Safe.limit h (by unfold k;omega))
    rw [List.cons_append] at g
    have j := childrenLength r u
    have d : (false::(z++children r u)).length≤2*n := by simp;omega
    obtain ⟨p,a⟩ := many _ _ _ _ d g
    have e : count (false::(z++children r u))=0 := by
      by_cases h₀ : count (false::(z++children r u))=0
      · exact h₀
      have t := Nat.le_of_dvd (Nat.pos_of_ne_zero h₀) a
      have f := atMost (false::(z++children r u))
      have v : 2*n<2^k := Nat.lt_log2_self
      omega
    rw [count,sum] at e
    have y := ratio r u
    rw [p] at y
    rw [evenTest,←positive,sum,count]
    cases r <;> simp [Bool.toNat] at e y ⊢ <;> omega
  exact pureA _ _ b

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Growth.Classify
