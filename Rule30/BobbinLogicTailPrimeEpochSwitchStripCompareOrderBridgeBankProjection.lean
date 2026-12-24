import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankRelay

/-! Simultaneous physical evolution of every initialized rank.
The correction at a rank depends only on the earlier assigned bits,
the common loading time and the elapsed time. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Projection
open Carrier (Agree ray)

def correction (t i : Nat) (w : Nat → Bool) (u : Nat) :=
  ray seed (phase t i w) (tap i) ^^ ray seed (phase t i w+u) (tap i)

theorem depends {t i u : Nat} {w z : Nat → Bool} (e : ∀j : Nat,j<i → w j=z j) :
    correction t i w u=correction t i z u := by
  have a : phase t i w=phase t i z := by rw [phase,phase,dependsOn _ _ w z i e]
  rw [correction,correction,a]

variable {x : Row} {t m i : Nat} {w : Nat → Bool} {q : Bool}

theorem earlier (h : installed x t m w q) (l : i<m) :
    Agree (↑(tap i)-1) (ray x t) (ray seed (phase t i w)) := by
  have d : tap i<tap m := taller defect l
  have c := (Relay.congruent t m w).trans (Relay.congruent t i w).symm
  have a := Nat.le_trans (settled defect (Nat.le_of_lt l)) (enough t m w)
  have e := Relay.same c a (enough t i w)
    (fun j b => (loaded t m w j (by omega)).trans (loaded t i w j b).symm)
  exact fun j b => (h.1 _ (by omega)).trans (e _ b)

theorem samePrefix (h : installed x t m w q) (l : i<m) :
    ∃y : Row,installed y t i w (w i) ∧ Agree (tap i) (ray x t) (ray y t) := by
  obtain ⟨y,g⟩ := Shield.possible t i w (w i)
  refine ⟨y,g,?_⟩
  intro j b
  by_cases a : j=↑(tap i)
  · subst j;exact (Bank.lower h i l).trans g.2.1.symm
  exact (earlier h l _ (by omega)).trans (g.1 _ (by omega)).symm

theorem lower (h : installed x t m w q) (l : i<m) (u : Nat) :
    ray x (t+u) (tap i)=(w i ^^ correction t i w u) := by
  obtain ⟨y,g,b⟩ := samePrefix h l
  have e := b.after u _ (Int.le_refl _)
  rw [←Carrier.add,←Carrier.add] at e
  exact e.trans (Bank.polarity g u)

theorem top (h : installed x t m w q) (u : Nat) :
    ray x (t+u) (tap m)=(q ^^ correction t m w u) := Bank.polarity h u

theorem simultaneous (h : installed x t m w q) (l : i≤m) (u : Nat) :
    ray x (t+u) (tap i)=(ray x t (tap i) ^^ correction t i w u) := by
  rcases Nat.eq_or_lt_of_le l with rfl|g
  · rw [h.2.1];exact top h u
  rw [Bank.lower h i g]
  exact lower h g u

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Projection
