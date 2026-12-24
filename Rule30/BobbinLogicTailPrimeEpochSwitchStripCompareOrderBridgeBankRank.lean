import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBank

/-! For a carrier with the one-site defect, the existing finite
search for Clock.Tap works at all periods divisible by four.
Each selected raw digit has a permanent zero neighbour to its west. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank
open Carrier (Agree ray background)
open Clock (Returns bound Tap seek)

def span (i : Nat) := 4*2^i

def rank (x : Row) (i : Nat) :=
  seek (fun t k => Carrier.sample x t k) (span i) 0 (bound (span i))

def ready (x : Row) (i : Nat) := (rank x i-1)*span i

theorem lapse (i : Nat) : 0<span i := Nat.mul_pos (by decide) (Nat.two_pow_pos _)

theorem double (i : Nat) : span (i+1)=span i+span i := by
  rw [span,span,Nat.pow_succ,←Nat.mul_assoc,Nat.mul_two]

theorem period (k : Nat) : ray background (4*k)=background := by
  induction k with
  | zero => funext j;simp [ray,Rule30.run]
  | succ k ih => rw [Nat.mul_succ,Carrier.add,ih,Carrier.cycle]

private theorem promote {x : Row} {j p : Nat} (a : Returns x j (j*p) p)
    (l : 0<p) (u : j+1≤bound p)
    (g : ray x ((j+1)*p+p) (↑(j+1:Nat))≠ray x ((j+1)*p) (↑(j+1:Nat))) :
    Tap x p (j+1) := by
  rw [Nat.succ_mul,Int.natCast_succ] at g
  have first : ray x (j*p+p) (↑j+1)≠ray x (j*p) (↑j+1) :=
    fun e => g ((a.extend e).later (Nat.le_add_right _ _) _ (Int.le_refl _))
  have c : Returns x (↑j+1) (j*p) (p+p) := by
    apply Returns.extend
    · simpa only [Nat.mul_two] using a.times 2
    rw [←Nat.add_assoc]
    exact (show ∀r s t : Bool,r≠s → s≠t → r=t by decide) _ _ _ g first
  refine ⟨by omega,u,by simpa using a,by simpa using c,?_⟩
  simp only [Nat.add_sub_cancel,Int.natCast_succ]
  intro t v
  apply (show ∀r s : Bool,r≠s → r=(!s) by decide) _ _
  intro e
  have z := (a.later v).extend e
  have large : t≤j*p+(p+p)*t := by
    have h := Nat.mul_le_mul_right t (show 1≤p+p by omega)
    omega
  have b := z.later large _ (Int.le_refl _)
  rw [show j*p+(p+p)*t+p=j*p+p+(p+p)*t by omega,
    (c.later (Nat.le_add_right (j*p) p)).times t _ (Int.le_refl _),
    c.times t _ (Int.le_refl _)] at b
  exact first b

private theorem locate {x : Row} (h : splitAtOne x) {p : Nat} (l : 0<p)
    (j fuel : Nat) (b : j+fuel=bound p) (a : Returns x j (j*p) p) :
    Tap x p (seek (fun t k => Carrier.sample x t k) p j fuel) := by
  induction fuel generalizing j with
  | zero =>
    rw [Nat.add_zero] at b
    subst j
    exact False.elim (noReturn h l _ a)
  | succ n ih =>
    rw [seek,Carrier.sample_eq,Carrier.sample_eq]
    split
    · rename_i g
      apply ih (j+1) (by omega)
      rw [Int.natCast_succ] at g ⊢
      exact (a.later (Nat.mul_le_mul_right p (Nat.le_succ j))).extend g
    exact promote a l (by omega) (by assumption)

theorem clock {x : Row} (h : splitAtOne x) (i : Nat) : Tap x (span i) (rank x i) := by
  apply locate h (lapse i) 0 _ (Nat.zero_add _)
  intro j v
  rw [Nat.zero_mul,Nat.zero_add,h.1.after (span i) _ v,h.1.after 0 _ v,span,period]
  simp [ray,Rule30.run]

theorem taller {x : Row} (h : splitAtOne x) {i j : Nat} (l : i<j) :
    rank x i<rank x j := by
  apply (clock h i).before (clock h j)
  rw [←double]
  exact Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow 2 l)

theorem settled {x : Row} (h : splitAtOne x) {i j : Nat} (l : i≤j) :
    ready x i≤ready x j := by
  have a : rank x i≤rank x j := by
    rcases Nat.eq_or_lt_of_le l with rfl|b
    · exact Nat.le_refl _
    exact Nat.le_of_lt (taller h b)
  exact Nat.mul_le_mul (Nat.sub_le_sub_right a 1)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) l))

theorem inside {x : Row} (h : splitAtOne x) (i : Nat) : 1<rank x i := by
  have a : Returns x 1 0 (span i) := by
    intro j l
    rw [Nat.zero_add,show ray x 0=x by funext k;simp [ray,Rule30.run]]
    by_cases f : j=1
    · subst j
      have e := Carrier.signal h.1 (span i)
      rw [span,period] at e
      exact Bool.xor_left_inj.mp e
    rw [h.1.after _ _ (by omega),span,period,h.1 _ (by omega)]
  have g := (clock h i).outside a
  omega

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank
