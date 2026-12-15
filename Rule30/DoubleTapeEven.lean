import Rule30.DoubleTapeObstruction

/-! An even return time extends by three more cells in four
repetitions. Three successive carry rays cannot all be adjacent. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction
open Ruler
open Transit.Front (Rays)

variable {x : Row} {j : Int} {t : Nat}

private def quartet (x : Row) (j : Int) (t u : Nat) :=
  frame x u j ^^ frame x (u+t) j ^^ frame x (u+t+t) j ^^ frame x (u+t+t+t) j

private theorem offset {s : Nat} {i : Int} (h : Rightmost (frame x s) x i) (u : Nat) :
    frame x (u+s) i=(!frame x u i) := by
  rw [Nat.add_comm,add]
  exact (show ∀ a b : Bool, a≠b → a=(!b) by decide) _ _ (Ruler.front h u).1

private theorem quartet.step (a : Rightmost (frame x t) x (j+2))
    (b : Rightmost (frame x (t+t)) x (j+1)) (u : Nat) :
    quartet x j t (u+1)=(!quartet x j t u) := by
  have high (s : Nat) := offset a s
  have mid (s : Nat) : frame x (s+t+t) (j+1)=(!frame x s (j+1)) := by
    rw [Nat.add_assoc]
    exact offset b s
  have next (s : Nat) :
      frame x (s+1) j=(frame x s j ^^ (frame x s (j+1) || frame x s (j+2))) := by
    rw [add,tick]
  rw [quartet,quartet,show u+1+t=u+t+1 by omega,show u+t+1+t=u+t+t+1 by omega,
    show u+t+t+1+t=u+t+t+t+1 by omega,next,next,next,next,
    mid (u+t),mid u,high (u+t+t),high (u+t),high u]
  exact (show ∀ a b c d p q r : Bool,
    ((a ^^ (p || r)) ^^ (b ^^ (q || !r)) ^^
     (c ^^ ((!p) || !!r)) ^^ (d ^^ ((!q) || !!!r)))=(!(a ^^ b ^^ c ^^ d)) by decide)
    _ _ _ _ _ _ _

theorem thirdReturns (a : Rightmost (frame x t) x (j+2))
    (b : Rightmost (frame x (t+t)) x (j+1)) (even : t%2=0) :
    frame x (t+t+(t+t)) j=x j := by
  have same (i : Nat) : quartet x j t (2*i)=quartet x j t 0 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [show 2*(i+1)=2*i+1+1 by omega,quartet.step a b,quartet.step a b,Bool.not_not,ih]
  have e := same (t/2)
  rw [show 2*(t/2)=t by omega,quartet,quartet,Nat.zero_add,Ruler.origin] at e
  rw [show t+t+(t+t)=t+t+t+t by omega]
  exact (show ∀ a b c d f : Bool, (b ^^ c ^^ d ^^ f)=(a ^^ b ^^ c ^^ d) → f=a by decide)
    _ _ _ _ _ e

private theorem extend {i : Int} (h : Returns x i t) (e : frame x t (i-1)=x (i-1)) :
    Returns x (i-1) t := by
  intro k hk
  by_cases eq : k=i-1
  · subst k;exact e
  exact h k (by omega)

/-- Return of three additional raw cells with at most two doublings. -/
theorem fourReturns (h : Returns x j t) (even : t%2=0) :
    Returns x (j-3) (t*4) := by
  rw [show t*4=t+t+(t+t) by omega]
  by_cases first : frame x t (j-1)=x (j-1)
  · rw [show j-3=j-1-1-1 by omega]
    exact (extend h first).twice.twice
  by_cases second : frame x (t+t) (j-1-1)=x (j-1-1)
  · rw [show j-3=j-1-1-1 by omega]
    exact (extend h.twice second).twice
  have a : Rightmost (frame x t) x (j-3+2) := by
    rw [show j-3+2=j-1 by omega]
    exact ⟨first,fun _ hi => h _ (by omega)⟩
  have b : Rightmost (frame x (t+t)) x (j-3+1) := by
    rw [show j-3+1=j-1-1 by omega]
    exact ⟨second,fun _ hi => h.twice _ (by omega)⟩
  have e := thirdReturns a b even
  rw [show j-1-1=j-3+1 by omega] at second
  intro k hk
  by_cases eq : k=j-3
  · subst k;exact e
  exact h.twice.twice _ (by omega)

theorem noThree {a : Nat → Int} (h : Rays x t a) (even : t%2=0) (k : Nat) :
    a (k+2)≤a k-3 := by
  have first := h k
  have ret : Returns x (a k+1) (t*2^k) := fun _ hi => first.2 _ (by omega)
  have longer := fourReturns ret (by rw [Nat.mul_mod,even];simp)
  have high : a (k+2)<a k+1-3 := by
    apply Int.lt_of_not_ge
    intro lo
    have e := longer _ lo
    rw [show t*2^k*4=t*2^(k+2) by rw [Nat.pow_add,Nat.mul_assoc]] at e
    exact (h (k+2)).1 e
  omega

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction
