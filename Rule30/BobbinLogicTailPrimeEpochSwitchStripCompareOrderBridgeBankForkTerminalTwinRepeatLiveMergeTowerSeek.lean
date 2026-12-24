import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTower

/-! Reuse Clock.seek and its finite bound after moving a
permanent complementing column to the origin. The finite
search must find a new complementing column, even when
the negative half-row is an active periodic circuit. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower
open Carrier (ray)
open Clock (Returns bound Tap seek)

variable {x : Row} {p q s j : Nat}

theorem Base.full (h : Base x p) : Returns x 0 0 (p+p) := by
  have a := h.west.times 2
  rw [Nat.mul_two] at a
  apply Returns.extend a
  rw [show (-1:Int)+1=0 by decide,←Nat.add_assoc,h.flip,h.flip,Bool.not_not]

private theorem choose (r : Returns x j (j*q) q) (l : 0<q) (b : j+1≤bound q)
    (a : ray x ((j+1)*q+q) (↑(j+1:Nat))≠ray x ((j+1)*q) (↑(j+1:Nat))) :
    Tap x q (j+1) := by
  rw [Nat.succ_mul,Int.natCast_succ] at a
  have z : ray x (j*q+q) (↑j+1)≠ray x (j*q) (↑j+1) :=
    fun e => a ((r.extend e).later (Nat.le_add_right _ _) _ (Int.le_refl _))
  have g : Returns x (↑j+1) (j*q) (q+q) := by
    apply Returns.extend
    · simpa only [Nat.mul_two] using r.times 2
    rw [←Nat.add_assoc]
    exact (show ∀u v w : Bool,u≠v → v≠w → u=w by decide) _ _ _ a z
  refine ⟨by omega,b,by simpa using r,by simpa using g,?_⟩
  simp only [Nat.add_sub_cancel,Int.natCast_succ]
  intro t h
  apply (show ∀u v : Bool,u≠v → u=(!v) by decide) _ _
  intro e
  have w : t≤j*q+(q+q)*t := by
    have u := Nat.mul_le_mul_right t (show 1≤q+q by omega)
    omega
  have f := ((r.later h).extend e).later w _ (Int.le_refl _)
  rw [show j*q+(q+q)*t+q=j*q+q+(q+q)*t by omega,
    (g.later (Nat.le_add_right (j*q) q)).times t _ (Int.le_refl _),
    g.times t _ (Int.le_refl _)] at f
  exact z f

theorem locate (h : Base x p) (l : 0<q) (i n : Nat) (u : i+n=bound q)
    (r : Returns x i (i*q) q) :
    Tap x q (seek (fun t k => Carrier.sample x t k) q i n) := by
  induction n generalizing i with
  | zero =>
    rw [Nat.add_zero] at u
    subst i
    exact False.elim (noReturn h l _ r)
  | succ n ih =>
    rw [seek,Carrier.sample_eq,Carrier.sample_eq]
    split
    · rename_i a
      apply ih (i+1) (by omega)
      rw [Int.natCast_succ] at a ⊢
      exact (r.later (Nat.mul_le_mul_right q (Nat.le_succ i))).extend a
    exact choose r l (by omega) (by assumption)

def rank (x : Row) (p : Nat) : Nat → Nat
  | 0 => 0
  | n+1 =>
    let q := p*2^(n+1)
    seek (fun t k => Carrier.sample x t k) q 0 (bound q)

theorem tap (h : Base x p) (n : Nat) :
    Tap x (p*2^(n+1)) (rank x p (n+1)) := by
  have l := Nat.mul_pos h.pos (Nat.two_pow_pos (n+1))
  apply locate h l 0 _ (Nat.zero_add _)
  rw [Nat.zero_mul,Nat.pow_succ,Nat.mul_comm _ 2,←Nat.mul_assoc,Nat.mul_two]
  exact h.full.times _

theorem higher (h : Base x p) {i j : Nat} (l : i<j) :
    rank x p i<rank x p j := by
  cases j with
  | zero => omega
  | succ j =>
    cases i with
    | zero => exact (tap h j).pos
    | succ i =>
      apply (tap h i).before (tap h j)
      rw [←Nat.mul_two,Nat.mul_assoc,←Nat.pow_succ]
      exact Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow 2 l)

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower
