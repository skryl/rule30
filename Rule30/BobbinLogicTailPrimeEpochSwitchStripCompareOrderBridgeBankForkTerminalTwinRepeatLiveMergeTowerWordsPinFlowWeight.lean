import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowOscillator

/-! A comparison that never gives different next values
to a common old bit can only lose disagreements. If the
weight stays equal then the whole mask is fixed. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow
open Carrier (ray)

def fresh (x y : Row) (t : Nat) (j : Int) :=
  ray x t j=ray y t j ∧ ray x (t+1) j≠ray y (t+1) j

def blocked (x y : Row) (i : Int) (s t : Nat) :=
  ∀u : Nat,s≤u → u<t → ∀j : Int,i≤j → j≤i+4 → ¬fresh x y u j

def count (x y : Row) (i : Int) (t : Nat) :=
  (mask x y t i).toNat+(mask x y t (i+1)).toNat+(mask x y t (i+2)).toNat+
    (mask x y t (i+3)).toNat+(mask x y t (i+4)).toNat

theorem bound (x y : Row) (i : Int) (t : Nat) : count x y i t≤5 := by
  unfold count
  exact (show ∀a b c d e : Bool,a.toNat+b.toNat+c.toNat+d.toNat+e.toNat≤5 by decide) _ _ _ _ _

variable {x y : Row} {i j : Int} {s t u v : Nat}

theorem monotone (a : blocked x y i s t) (l : s≤u) (m : u≤v) (r : v≤t)
    (f : i≤j) (g : j≤i+4) : (mask x y v j).toNat≤(mask x y u j).toNat := by
  induction v with
  | zero => simp [Nat.eq_zero_of_le_zero m]
  | succ v ih =>
    rcases Nat.eq_or_lt_of_le m with b|b
    · simp [b]
    apply Nat.le_trans _ (ih (by omega) (by omega))
    unfold mask
    exact (show ∀a b c d : Bool,¬(a=b ∧ c≠d) → (c ^^ d).toNat≤(a ^^ b).toNat
      by decide) _ _ _ _ (a v (by omega) (by omega) _ f g)

theorem decay (a : blocked x y i s t) (l : s≤u) (m : u≤v) (r : v≤t) :
    count x y i v≤count x y i u := by
  unfold count
  have g := fun (j : Int) => @monotone x y i j s t u v a l m r
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (g _ (by omega) (by omega)) (g _ (by omega) (by omega)))
    (g _ (by omega) (by omega))) (g _ (by omega) (by omega))) (g _ (by omega) (by omega))

theorem equal (a : blocked x y i s t) (l : s≤u) (r : u≤t)
    (v : count x y i s≤count x y i u) (j : Int) (f : i≤j) (g : j≤i+4) :
    mask x y u j=mask x y s j := by
  have e (d : Int) (p : i≤d) (q : d≤i+4) :=
    monotone a (Nat.le_refl s) l r p q
  have c0 := e i (by omega) (by omega)
  have c1 := e (i+1) (by omega) (by omega)
  have c2 := e (i+2) (by omega) (by omega)
  have c3 := e (i+3) (by omega) (by omega)
  have c4 := e (i+4) (by omega) (by omega)
  unfold count at v
  apply (show ∀a b : Bool,a.toNat=b.toNat → a=b by decide) _ _
  have d : j=i ∨ j=i+1 ∨ j=i+2 ∨ j=i+3 ∨ j=i+4 := by omega
  rcases d with rfl|rfl|rfl|rfl|rfl <;> omega

theorem fall (a : blocked x y i s t) (g : ¬steady x y i s t) :
    count x y i t<count x y i s := by
  apply Nat.lt_of_not_ge
  intro b
  apply g
  intro u l r
  exact equal a l r (Nat.le_trans b (decay a l r (Nat.le_refl _)))

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow
