import Rule30.BobbinRelayRailTwinStageTurnGatedParitySweepVisit

/-!
The first high digit distinguishes a changed zero by its rank. The index comparison remains separate from the alarm.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- Double only the initial front. Then subtracting one from that
physical count decrements its represented high part as well as
recording the presence of a rear payment in the low bit. -/
def launch (n i j : Nat) (c : Bool) := initial (extent (n+1)) (2*i) j c
def total (n i j : Nat) := pulses (extent (n+1)) (2*i) j

theorem low (n i j : Nat) : odd (total n i j)=(j != 0) := by
  unfold total pulses bias credit odd
  cases j <;> simp <;> omega

theorem twoMod (k a b : Nat) (h : 0<a) (e : b≤1) :
    (2*k+b)%(a*2)=2*(k%a)+b := by
  have g := Nat.mod_add_div k a
  have v := Nat.mod_lt k h
  have t : a*2*(k/a)=2*(a*(k/a)) := by rw [Nat.mul_comm a 2,Nat.mul_assoc]
  rw [show 2*k+b=2*(k%a)+b+a*2*(k/a) by omega,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega : 2*(k%a)+b<a*2)]

variable {n i j m : Nat}

theorem digits (h : Rear.cost j≤i) (l : m≤n) :
    (total n i j%2^(m+1)=(j != 0).toNat%2^(m+1)) ↔
      (i-Rear.cost j)%2^m=0 := by
  have d : Rear.cost j≤1 := by unfold Rear.cost;cases j <;> simp
  have u : 2*i-Rear.cost j=2*(i-Rear.cost j)+Rear.cost j := by omega
  have p : 0<2^m := Nat.pow_pos (by decide)
  change (pulses (extent (n+1)) (2*i) j%2^(m+1)=Rear.cost j%2^(m+1)) ↔ _
  rw [Contrast.residueAt (by omega) (by omega : m+1≤n+1),u,Nat.pow_succ,
    twoMod _ _ _ p d,Nat.mod_eq_of_lt (by omega : Rear.cost j<2^m*2)]
  omega

theorem zeroTest (a : i<2^n) (h : Rear.cost j≤i)
    (g : Contrast.Digit (m+1) (total n i j) (j != 0).toNat) :
    (n≤m ↔ i-Rear.cost j=0) ∧ (m<n → Contrast.Digit m (i-Rear.cost j) 0) := by
  have u (e : m<n) : Contrast.Digit m (i-Rear.cost j) 0 := by
    unfold Contrast.Digit
    rw [Nat.zero_mod,Nat.zero_mod]
    exact ⟨(digits h (Nat.le_of_lt e)).mp g.1,fun t => g.2 ((digits h e).mpr t)⟩
  refine ⟨⟨?_,?_⟩,u⟩
  · intro l
    have v : 2^(n+1) ∣ (2^(m+1) : Nat) := Nat.pow_dvd_pow _ (by omega)
    have r := congrArg (fun s => s%2^(n+1)) g.1
    dsimp only at r
    rw [Nat.mod_mod_of_dvd _ v,Nat.mod_mod_of_dvd _ v] at r
    have z := (digits h (Nat.le_refl n)).mp r
    rw [Nat.mod_eq_of_lt (by omega : i-Rear.cost j<2^n)] at z
    exact z
  intro e
  apply Nat.le_of_not_gt
  intro l
  exact (u l).2 (by rw [e])

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep
