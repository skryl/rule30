import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkHuge
import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkMemory

/-! The two finite comparisons in a certificate yield a permanent
address and a common read schedule. The argument is independent
of the size and settling time of the register. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork
open Carrier (ray Agree)
open Clock (Returns)
open Rule30.WriteChain.Bank

variable {x y : Row} {t j p : Nat}

theorem Certificate.forward (h : Certificate x y t j p) :
    Agree j (ray x (t+p)) (ray y t) := by
  intro i l
  by_cases b : i=↑j
  · subst i;rw [h.change,h.high]
  exact (h.cycle _ (by omega)).trans (h.same _ (by omega))

theorem Certificate.period (h : Certificate x y t j p) :
    Returns x j t (p+p) ∧ Returns y j t (p+p) := by
  have a : Returns x j t (p+p) := by
    intro i l
    by_cases b : i=↑j
    · subst i;rw [←Nat.add_assoc,h.back,h.low]
    have z : Returns x (↑j-1) t p := h.cycle
    have c := z.times 2 i (by omega)
    rwa [Nat.mul_two] at c
  have b := h.forward.after (p+p)
  rw [←Carrier.add,←Carrier.add] at b
  refine ⟨a,?_⟩
  intro i l
  exact (b i l).symm.trans (((a.later (Nat.le_add_right t p)) i l).trans (h.forward _ l))

theorem Certificate.permanent (h : Certificate x y t j p) (hp : 0<p)
    (u : Nat) (l : t≤u) : Address x y u j :=
  Fork.permanent ⟨h.same,by rw [h.low,h.high];decide⟩ h.period.1 h.period.2 (by omega) l

theorem Certificate.read (h : Certificate x y t j p) (k : Nat) :
    ray x (t+p+(p+p)*k) j=false ∧ ray y (t+p+(p+p)*k) j=true := by
  have a := h.forward.after p j (Int.le_refl _)
  rw [←Carrier.add,←Carrier.add,h.back] at a
  have b := Nat.le_add_right t p
  exact ⟨((h.period.1.later b).times k _ (Int.le_refl _)).trans h.change,
    ((h.period.2.later b).times k _ (Int.le_refl _)).trans a.symm⟩

def destination (q : Bool) : Int := if q then 118 else 214124

theorem hugeNear (u : Nat) : Address (huge true false) (huge true true) u 118 := by
  have g : Agree 117 (huge true false) (huge true true) := by
    intro i l
    rw [through _ _ _ (by omega),through _ _ _ (by omega),Window.below _ _ l]
  exact ⟨g.after u,(precise true u).mpr (Or.inr rfl)⟩

theorem hugeAddress (h : certificate) (q : Bool) (u : Nat) (l : 310000≤u) :
    Address (huge q false) (huge q true) u (destination q) := by
  cases q
  · exact Certificate.permanent h (by decide) u l
  exact hugeNear u

theorem nearRead (r : Bool) (k : Nat) : ray (huge true r) (16*k) 118=r := by
  have a := Window.selected r
  have g : Returns (Window.pins true r) 118 0 16 := by
    intro i l
    by_cases b : i=118
    · subst i
      have f := flips a 8
      have e := flips a 0
      rw [show span 1=8 by rfl,Bank.get,Bank.get,Shield.secondRank] at f e
      exact f.trans ((congrArg Bool.not e).trans (Bool.not_not _))
    have f := unchanged a 8
    have e := unchanged a 0
    rw [show span 1=8 by rfl,Shield.secondRank] at f e
    exact (f i (by omega)).trans (e i (by omega))
  have v := g.times k 118 (by decide)
  rw [Nat.zero_add,show ray (Window.pins true r) 0=Window.pins true r by
    funext i;simp [ray,Rule30.run]] at v
  exact ((through true r).after _ _ (by decide)).trans (v.trans (Window.literalPins true r).2.1)

theorem hugeRead (h : certificate) (q r : Bool) (k : Nat) :
    ray (huge q r) (310016+32*k) (destination q)=r := by
  cases q with
  | false =>
    have g := Certificate.read h k
    cases r
    · exact g.1
    exact g.2
  | true =>
    rw [show 310016+32*k=16*(19376+2*k) by omega]
    exact nearRead _ _

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork
