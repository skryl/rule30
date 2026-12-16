import Rule30.CouplerStripeFlank

/-! An explicit bound on returns with arbitrary phases and arbitrary
positive time increments, for gates with a common western Flare region. -/
namespace Rule30.Coupler.Stripe
open Center.Reverse (word short)
open Center (word_bit)
set_option maxRecDepth 8192
set_option maxHeartbeats 460000
set_option Elab.async false

variable {x y z : Row} {a b i : Int} {m n t : Nat}

def capacity (a b : Int) := 2^width a b

theorem budget {f : Nat → Row} (g : East (f 0) b)
    (h : ∀j≤n,West (f j) a) (u : ∀j<n,Prior (f j) (f (j+1))) :
    n<capacity a b := by
  have w (k : Nat) (l : k≤n) : East (f k) b := by
    induction k with
    | zero => exact g
    | succ k ih => exact (u k l).east (ih (by omega))
  have e (j k : Nat) (l : j<k) (d : k≤n) : Prior (f j) (f k) := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases q : j=k
      · rw [q];exact u k d
      exact (ih (by omega) (by omega)).trans (u k d)
  obtain ⟨j,k,l,d,r⟩ := Cascade.duplicate (2^width a b)
    (fun j => word (f j) (a-143) (width a b)) (fun _ => short ..)
  apply Classical.byContradiction
  intro v
  unfold capacity at v
  have t := e j k l (by omega)
  have p := unique (h j (by omega)) (h k (by omega)) (w j (by omega)) (w k (by omega)) r
  rw [p] at t
  exact noCycle (h k (by omega)) (w k (by omega)) t

def Complete (P : Row → Prop) := ∀x,P x → ∃y,P y ∧ Prior x y

theorem limited {P : Row → Prop} (h : ∀x,P x → West x a) (p : P x) (g : East x b) :
    ¬Complete P := by
  intro r
  let sel (u : {z // P z}) : {z // P z} :=
    ⟨Classical.choose (r u.val u.property),(Classical.choose_spec (r u.val u.property)).1⟩
  let f : Nat → {z // P z} := Nat.rec ⟨x,p⟩ (fun _ u => sel u)
  have e (j : Nat) : Prior (f j).val (f (j+1)).val :=
    (Classical.choose_spec (r (f j).val (f j).property)).2
  exact Nat.lt_irrefl _ (budget (n:=capacity a b) (a:=a) (b:=b) (f:=fun j => (f j).val)
    g (fun j _ => h _ (f j).property) (fun j _ => e j))

theorem flare {P : Row → Prop} (c : Cylinder P) (h : ∀x,P x → West x a) :
    ¬Complete P := by
  obtain ⟨x,b,_,f⟩ := c
  let y := fun i => if i<b then x i else bg b i
  exact limited h (f y (fun _ l => if_pos l)) (b:=b)
    ⟨bg b,even b,fun _ l => if_neg (by omega)⟩

end Rule30.Coupler.Stripe
