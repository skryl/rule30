import Rule30.CouplerStripeAbacusReturn

/-! At the eight-pair restoration the three-site tag identifies
the displacement of the remaining register. All higher taps are
raw physical cells on this same row. In fact a full interval of
intervening cells still agrees with the advanced register. -/
namespace Rule30.WriteChain.Abacus
open Strip Halo
open Rule30.Coupler
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def remote (x : Row) (i : Nat) (r : Fin 8) (k : Nat) :=
  x (2*↑i+3-↑(finish r)+↑(Counter.tap k))

def reference (n : Nat) (r : Fin 8) := epoch n+finish r
def sample (x : Row) (i n k : Nat) :=
  let r := tag x i
  if k<3 then Counter.read (reference n r+r.val) (Counter.tap k)
  else remote x i r k

theorem embedded {n k : Nat} (l : k<width n) :
    Counter.tap k≤Counter.tap (n+2) ∧ Counter.ready k≤Counter.start (width n) := by
  have e : k≤n+2 := by unfold width at l;omega
  refine ⟨?_,Counter.ready_mono e⟩
  rcases Nat.eq_or_lt_of_le e with rfl|p
  · exact Nat.le_refl _
  exact Nat.le_of_lt (Counter.increasing p)

variable {x : Row} {n a b : Nat}

theorem Loaded.preserved (h : Loaded x n a b) (d : Nat) (l : d≤53)
    (j : Int) (p : 104≤j) (q : j≤limit n) :
    run x (b+d) (port b+3-↑d+j)=phase n (a+b+d) j :=
  h.contact d _ (by omega) q

theorem Loaded.higher (h : Loaded x n a b) (k : Nat) (l : 3≤k) (u : k<width n) :
    let r := octet (a+b)
    remote (run x (b+finish r)) (head b) r k=
      Counter.read (reference n r+(a+b)) (Counter.tap k) := by
  let r := octet (a+b)
  have e := embedded u
  have g := h.preserved (finish r) (intervals r).2 (↑(Counter.tap k))
    (by have := far l;omega) (by have := bounds n;omega)
  rw [phase,show epoch n+(a+b+finish r)=reference n r+(a+b) by unfold reference;omega,
    ←Counter.read_eq] at g
  exact g

private theorem lowPhase (n v k : Nat) (u : k<3) :
    let r := octet v
    Counter.read (reference n r+r.val) (Counter.tap k)=
      Counter.read (reference n r+v) (Counter.tap k) := by
  let r := octet v
  have b := bounds n
  have a := embedded (n:=n) (k:=k) (by unfold width;omega)
  have s : Counter.ready k≤reference n r+r.val := by unfold reference;omega
  have d : 2^k+2^k ∣ 8 := by
    rw [←Nat.mul_two,←Nat.pow_succ,show (8:Nat)=2^3 by decide]
    exact Nat.pow_dvd_pow 2 u
  obtain ⟨q,w⟩ := d
  have g := ((Counter.clock k).cycle.later s).times (q*(v/8))
  have e : reference n r+r.val+(2^k+2^k)*(q*(v/8))=reference n r+v := by
    rw [←Nat.mul_assoc,←w]
    dsimp [r,octet]
    omega
  have p := g _ (Int.le_refl _)
  rw [e,←Counter.read_eq,←Counter.read_eq] at p
  exact p.symm

theorem Loaded.samples (h : Loaded x n a b) (k : Nat) (u : k<width n) :
    let r := octet (a+b)
    sample (run x (b+finish r)) (head b) n k=
      Counter.read (reference n r+(a+b)) (Counter.tap k) := by
  dsimp only [sample]
  rw [h.tagged]
  split
  · exact lowPhase _ _ _ (by assumption)
  exact h.higher k (by omega) u

end Rule30.WriteChain.Abacus
