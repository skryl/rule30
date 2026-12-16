import Rule30.PentaTollSwiftHoldPruneLine

/-! A lower bound for the first statically reachable address.
Each frame start either still contains a whole starting symbol or
has another marker one frame earlier. The latter gives a uniform
lower bound even after the digit sequence wraps modulo P. -/
namespace Rule30.Penta.Toll.Swift.Hold.Reach
open Nine Nine.Code
set_option Elab.async false
set_option maxHeartbeats 1000000

theorem marker {n j : Nat} (h : distance n j<n) : (j/9^distance n j)%3=2 := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    rw [distance] at h ⊢
    split
    · rename_i e
      rw [Nat.pow_zero,Nat.div_one,e]
    rename_i e
    rw [if_neg e] at h
    rw [Nat.pow_succ,Nat.mul_comm (9^_),←Nat.div_div_eq_div_mul]
    exact ih (by omega)

variable {α : Type} (c : Code α)

def frame (j : Nat) := j/9^(c.age j)%9^(c.depth+2)

theorem low (j : Nat) : frame c j≤j :=
  Nat.le_trans (Nat.mod_le _ _) (Nat.div_le_self _ _)

theorem trim {j : Nat} (h : c.age j≤c.depth) : frame c (j%c.period)=frame c j := by
  have l : Local (c.depth+2) (fun k => k%9^(c.depth+2)) :=
    fun k i => Nat.add_mul_mod_self_left _ _ _
  have r : c.age (j%c.period)=c.age j := modulo c c.ageLocal _
  rw [frame,frame,r]
  exact modulo c (f:=fun k => k/9^(c.age j)%9^(c.depth+2)) ((l.skip (c.age j)).extend
    (show c.depth+2+c.age j≤c.window by unfold window;omega)) j

theorem reset {j : Nat} (h : c.age j=0) (a : j/9^(c.depth+1)%3=2) :
    2*9^(c.depth+1)≤frame c j := by
  rw [frame,h,Nat.pow_zero,Nat.div_one]
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0<9))).mp
  rw [Nat.pow_succ 9 (c.depth+1),Nat.mod_mul_right_div_self]
  omega

theorem inheritFrame {j i : Nat} (e : c.age j<c.depth) (l : i<3) :
    frame c (c.child j i)=frame c j := by
  have f := (c.nextDigit (j:=j) l).2.2
  have b : c.age j<(c.encode (c.start j)).length := by rw [c.width];exact e
  have d : c.side j<2 := by
    rw [side,List.getElem?_eq_getElem (by rw [c.width];exact e)]
    cases (c.encode (c.start j))[c.age j] <;> decide
  have u := (c.nextDigit (j:=j) l).1
  have g : c.age (c.child j i)=c.age j+1 := by
    rw [age,distance,if_neg (by omega),u,shorter (d:=c.depth) (j:=j) (Nat.le_of_lt e)]
    rfl
  rw [frame,frame,g,Nat.pow_succ,Nat.mul_comm (9^_),←Nat.div_div_eq_div_mul,u]

theorem nextFrame {j i : Nat} (e : c.age j=c.depth) (l : i<3) :
    2*9^(c.depth+1)≤frame c (c.child j i) := by
  have d : c.side j=2 := by
    rw [side,List.getElem?_eq_none (by rw [e,c.width];exact Nat.le_refl _)]
    rfl
  apply reset c (c.endAge ((c.nextDigit (j:=j) l).2.2.trans d))
  rw [Nat.pow_succ,Nat.mul_comm (9^_),←Nat.div_div_eq_div_mul,(c.nextDigit (j:=j) l).1,←e]
  exact marker (n:=c.depth+1) (by change c.age j<c.depth+1;omega)

theorem floor (roots : List α) (lamp : α → Nat → Bool) (m : Nat)
    (r : ∀u,u∈roots → m≤c.root u) (w : m≤2*9^(c.depth+1))
    {j : Nat} (h : gate c roots lamp j=true) : m≤j%c.period := by
  suffices c.openAt (j%c.period)=true ∧ m≤frame c (j%c.period) from
    Nat.le_trans this.2 (low c _)
  apply least c roots lamp (S:=fun a => c.openAt a=true ∧ m≤frame c a) _ _ h
  · intro u v
    have a := c.openRoot u 0
    rw [Nat.mul_zero,Nat.zero_add] at a
    have d := space (c.encode u).reverse
    rw [List.length_reverse,c.width] at d
    have f : c.root u<9^(c.depth+2) := by rw [Nat.pow_add];unfold root;omega
    refine ⟨a,?_⟩
    rw [frame,c.endAge (by unfold root;omega),Nat.pow_zero,Nat.div_one,Nat.mod_eq_of_lt f]
    exact r u v
  intro a i g l _
  have z : c.openAt ((3*a+i)/3)=true := by rw [show (3*a+i)/3=a by omega];exact g.1
  have u : c.openAt (c.route 1 (3*a+i))=true := by
    rw [route,Nat.mul_one]
    exact (openCopy z _ (c.tritBound _)).mpr rfl
  have t : c.route 1 (3*a+i)%c.period=c.child a i%c.period := by
    rw [route,show (3*a+i)/3=a by omega,tritAt,if_pos (openMarked g.1),
      show c.period*1+3*(3*a+i)+c.side a=c.child a i+c.period*1 by unfold child;omega,
      Nat.add_mul_mod_self_left]
  have d : c.openAt (c.child a i)=true := by
    rw [←modulo c c.openPeriod,t] at u
    rwa [modulo c c.openPeriod] at u
  rw [modulo c c.openPeriod,t,trim c (openMarked d)]
  refine ⟨u,?_⟩
  rcases Nat.lt_or_eq_of_le (openMarked g.1) with y|y
  · rw [inheritFrame c y l];exact g.2
  exact Nat.le_trans w (nextFrame c y l)

end Rule30.Penta.Toll.Swift.Hold.Reach
