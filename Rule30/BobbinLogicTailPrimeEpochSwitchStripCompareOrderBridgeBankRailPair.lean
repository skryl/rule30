import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankRail

/-! A later register has some write decision that distinguishes
the two half-periods of any earlier register. Delaying observation
by the half-period of the later register selects either old target
without changing the lower input. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Rail
open Carrier (Agree ray)
open Trio (bit)

structure Pair (x : Row) (s i j p h : Nat) : Prop where
  order : i<j
  small : 0<p
  large : 0<h
  ratio : (p+p)∣h
  left : ∀t : Nat,s≤t → Active x t i p
  right : ∀t : Nat,s≤t → Active x t j h

variable {x : Row} {t n m r s i j p h u : Nat} {w : Nat → Bool} {q : Bool}

theorem positions (b : installed x t r w q) (l : n<m) :
    Pair x (fromTime x t m) (dest x t n) (dest x t m) (span n) (span m) := by
  have c := alignedRow b
  refine ⟨taller c l,lapse n,lapse m,?_,?_,fun y a => active b m y a⟩
  · rw [←double]
    exact Nat.mul_dvd_mul_left 4 (Nat.pow_dvd_pow 2 l)
  intro y a
  exact active b n y (Nat.le_trans (Nat.add_le_add_left
    (settled c (Nat.le_of_lt l)) _) a)

theorem returns {d : Nat} (a : Active x u i d) (b : Active x (u+d) i d) :
    Clock.Returns x i u (d+d) := by
  intro j l
  rw [←Nat.add_assoc]
  by_cases e : j=↑i
  · subst j;rw [b.flip,a.flip,Bool.not_not]
  exact (b.lower _ (by omega)).trans (a.lower _ (by omega))

theorem leftAt (a : Pair x s i j p h) (l : s≤u) :
    Agree i (ray x (u+h)) (ray x u) := by
  have g := returns (a.left u l) (a.left (u+p) (by omega))
  obtain ⟨k,e⟩ := a.ratio
  rw [e]
  exact g.times k

theorem rightAt (a : Pair x s i j p h) (l : s≤u) (k : Nat) :
    Agree j (ray x (u+(h+h)*k)) (ray x u) :=
  (returns (a.right u l) (a.right (u+h) (by omega))).times k

theorem witness (a : Pair x s i j p h) (l : s≤u) :
    ∃v : Nat,u≤v ∧ v<u+j ∧ source x v j≠source x (v+p) j := by
  have z := a.order
  apply Classical.byContradiction
  intro bad
  have g : samePair x x u (u+p) (↑j-2) j := by
    intro b r
    have f : source x (u+b) j=source x (u+b+p) j :=
      Classical.byContradiction (fun e => bad ⟨u+b,by omega,by omega,e⟩)
    rw [show (↑j:Int)-2+1=↑j-1 by omega,show u+p+b=u+b+p by omega]
    exact ⟨f,(a.right _ (by omega)).zero.trans (a.right _ (by omega)).zero.symm⟩
  have e := g.recover (by omega) i (by omega) (by omega)
  rw [(a.left u l).flip] at e
  exact (show ∀b : Bool,b≠(!b) by decide) _ e

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Rail
