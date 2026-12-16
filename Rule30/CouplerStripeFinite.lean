import Rule30.CouplerStripeRank

/-! No nonconstant finite-window test can be invariant under a positive
queue stride, even with just one direction of the implication. -/
namespace Rule30.Coupler.Stripe
open Center.Reverse (word short)
open Center (word_bit)
set_option maxRecDepth 8192
set_option maxHeartbeats 460000
set_option Elab.async false

variable {x y z : Row} {a b i : Int} {m n t : Nat}

def Bounded (P : Row → Prop) (a : Int) (m : Nat) :=
  ∀ ⦃x y⦄, Match x y a m → (P x ↔ P y)

variable {P : Row → Prop}

theorem drop (h : Bounded P a (m+1)) (r : ∀x,P (ray x t) ↔ P x) (j : 0<t) :
    Bounded P a m := by
  intro x y e
  obtain ⟨u,v,f,g,d⟩ := separation e t
  exact (h g).symm.trans ((r u).trans
    ((h (x:=u) (y:=v) (fun i l b => f i l (by omega))).trans ((r v).symm.trans (h d))))

theorem flat (h : Bounded P a m) (r : ∀x,P (ray x t) ↔ P x) (j : 0<t) :
    ∀x y,P x ↔ P y := by
  induction m with
  | zero => exact fun _ _ => h (fun _ _ _ => by omega)
  | succ m ih => exact ih (drop h r j)

theorem both (h : Bounded P a m) (c : ∀x,P (ray x t) → P x) :
    ∀x,P (ray x t) ↔ P x := by
  intro x
  refine ⟨c x,?_⟩
  intro p
  let k := m+2*t
  let u := fun i => if i<a+↑k then x i else false
  have q : Match u x a k := fun _ _ d => if_pos d
  have b : Tail u blank (a+↑k) := fun _ e => if_neg (by omega)
  have w := finiteRay b t
  have e : P (ray u (2^k*t)) := (h (x:=ray u (2^k*t)) (y:=x)
    (fun i g d => (w i g).trans (q i g (by unfold k;omega)))).mpr p
  have go (n : Nat) (l : 0<n) (r : P (ray u (n*t))) : P (ray u t) := by
    induction n with
    | zero => omega
    | succ n ih =>
      rw [Nat.succ_mul,rayAdd] at r
      by_cases z : n=0
      · rwa [z,Nat.zero_mul,atZero] at r
      exact ih (by omega) (c _ r)
  exact (h (cone (t:=t) q)).mp (go _ (Nat.two_pow_pos _) e)

theorem uniform (h : Bounded P a m) (c : ∀x,P (ray x t) → P x) (j : 0<t) :
    ∀x y,P x ↔ P y := flat h (both h c) j

theorem uniformForward (h : Bounded P a m) (c : ∀x,P x → P (ray x t)) (j : 0<t) :
    ∀x y,P x ↔ P y := by
  have y := uniform (P:=fun x=>¬P x) (a:=a) (m:=m) (fun _ _ e => not_congr (h e))
    (fun x p => mt (c x) p) j
  intro x z
  exact ⟨fun u => Classical.byContradiction (fun v => (y x z).mpr v u),
    fun u => Classical.byContradiction (fun v => (y x z).mp v u)⟩

end Rule30.Coupler.Stripe
