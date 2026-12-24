import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankFork

/-! Two equal prefixes stay equal. Once the first disagreement
lies in two recurring prefixes it stays at that exact moving site. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork
open Carrier (ray Agree)
open Clock (Returns)

def Address (x y : Row) (t : Nat) (j : Int) :=
  Agree (j-1) (ray x t) (ray y t) ∧ ray x t j≠ray y t j

variable {x y : Row} {t u p : Nat} {j : Int}

theorem common (h : Agree j (ray x t) (ray y t)) (l : t≤u) :
    Agree j (ray x u) (ray y u) := by
  have g := h.after (u-t)
  rwa [←Carrier.add,←Carrier.add,Nat.add_sub_of_le l] at g

theorem before (a : Agree (j-1) (ray x u) (ray y u)) (l : u≤t)
    (v : ray x t j≠ray y t j) : Address x y u j := by
  refine ⟨a,?_⟩
  intro e
  have g : Agree j (ray x u) (ray y u) := by
    intro k b
    by_cases f : k=j
    · rwa [f]
    exact a _ (by omega)
  exact v (common g l _ (Int.le_refl _))

theorem permanent (a : Address x y t j) (b : Returns x j t p) (c : Returns y j t p)
    (z : 0<p) (l : t≤u) : Address x y u j := by
  have f : u≤t+p*u := by
    have g := Nat.mul_le_mul_right u (show 1≤p by omega)
    omega
  apply before (common a.1 l) f
  rw [b.times u _ (Int.le_refl _),c.times u _ (Int.le_refl _)]
  exact a.2

theorem unique {i : Int} (a : Address x y t i) (b : Address x y t j) : i=j := by
  rcases Int.lt_trichotomy i j with e|e|e
  · exact False.elim (a.2 (b.1 i (by omega)))
  · exact e
  exact False.elim (b.2 (a.1 j (by omega)))

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork
