import Rule30.CouplerStripeRay

/-! A nonconstant finite test in this frame gains exactly two positions
of eastern dependence per tick. Construct pairs realizing this bound. -/
namespace Rule30.Coupler.Stripe
open Center.Reverse (word short)
open Center (word_bit)
set_option maxRecDepth 8192
set_option maxHeartbeats 460000
set_option Elab.async false

variable {x y z : Row} {a b i : Int} {m n t : Nat}

def dot (b : Int) (q : Bool) : Row := fun i => if i=b then q else false

theorem leading (b : Int) (q : Bool) (t : Nat) (i : Int) (l : i+2*t≤b) :
    ray (dot b q) t i=dot b q (i+2*t) := by
  induction t generalizing i with
  | zero => simp [atZero]
  | succ t ih =>
    rw [onRay,ih _ (by omega),ih _ (by omega),ih _ (by omega),
      show i+2+2*t=i+2*↑(t+1:Nat) by omega]
    have z : dot b q (i+2*t)=false := if_neg (by omega)
    have u : dot b q (i+1+2*t)=false := if_neg (by omega)
    rw [z,u]
    cases dot b q (i+2*↑(t+1:Nat)) <;> rfl

def changeAt (x : Row) (a : Int) (q : Bool) : Row :=
  fun i => if i=a then x i ^^ q else x i

theorem changed (x : Row) (a : Int) (q : Bool) (t : Nat) :
    ray (changeAt x a q) t a=(ray x t a ^^ q) := by
  have d := difference (a:=a) (x:=changeAt x a q) (y:=x)
    (fun i l => if_neg (by omega)) t
  rw [changeAt,if_pos rfl] at d
  exact (show ∀u v w q : Bool, (u ^^ v)=((w ^^ q) ^^ w) → u=(v ^^ q)
    by decide) _ _ _ _ d

theorem separation (e : Match x y a m) (t : Nat) :
    ∃u v, Match u v a (m+2*t) ∧
      Match (ray u t) x a (m+1) ∧ Match (ray v t) y a (m+1) := by
  induction m generalizing a with
  | zero =>
    let b := a+2*t
    refine ⟨dot b (x a),dot b (y a),?_,?_,?_⟩
    · intro i _ l
      simp [dot,show i≠b by unfold b;omega]
    all_goals
      intro i g h
      rw [show i=a by omega,leading _ _ _ _ (by unfold b;omega),dot,if_pos rfl]
  | succ m ih =>
    obtain ⟨u,v,f,g,h⟩ := ih (a:=a+1) (fun j l d => e j (by omega) (by omega))
    let q := ray u t a ^^ x a
    let r := ray v t a ^^ y a
    refine ⟨changeAt u a q,changeAt v a r,?_,?_,?_⟩
    · intro i l d
      by_cases z : i=a
      · subst i
        let u' := fun j => if j=a then v j else u j
        have p := cone (a:=a) (m:=1) (t:=t) (x:=u') (y:=v)
          (fun j b c => by
            by_cases k : j=a
            · exact if_pos k
            exact (if_neg k).trans (f j (by omega) (by omega))) a (by omega) (by omega)
        have s := difference (a:=a) (x:=u') (y:=u) (fun j l => if_neg (by omega)) t
        rw [p,show u' a=v a from if_pos rfl] at s
        rw [changeAt,changeAt,if_pos rfl,if_pos rfl]
        unfold q r
        rw [e a (by omega) (by omega)]
        exact (show ∀b c d e w : Bool, (d ^^ b)=(e ^^ c) →
          (c ^^ (b ^^ w))=(e ^^ (d ^^ w)) by decide) _ _ _ _ _ s
      rw [changeAt,changeAt,if_neg z,if_neg z]
      exact f i (by omega) (by omega)
    · intro i l d
      by_cases z : i=a
      · subst i
        simp [changed,q,← Bool.xor_assoc]
      have r : Tail (changeAt u a q) u (a+1) := fun j k => if_neg (by omega)
      exact (rayTail r t i (by omega)).trans (g i (by omega) (by omega))
    intro i l d
    by_cases z : i=a
    · subst i
      simp [changed,r,← Bool.xor_assoc]
    have z' : Tail (changeAt v a r) v (a+1) := fun j k => if_neg (by omega)
    exact (rayTail z' t i (by omega)).trans (h i (by omega) (by omega))

end Rule30.Coupler.Stripe
