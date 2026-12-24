import Rule30.BobbinRelayRailTwinStageTurnGatedParitySweepGatePlan

/-!
A hit selects the marked ray. On every miss the entire k-slot read aperture stays strictly below it.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep.Mark.Join.Gate
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {n i j : Nat}

theorem enough (f : i<2^n) (k : Nat) : i<2^(rank n k+1) :=
  Nat.lt_of_lt_of_le f (Nat.pow_le_pow_right (by decide) (by unfold rank;omega))

theorem ample (f : i<2^n) (k : Nat) : i≤size n k ∧ 2*i≤size n k := by
  have a := enough f k
  have b : 2*i<2^(rank n k+2) := by
    rw [show 2^(rank n k+2)=2^(rank n k+1)*2 from Nat.pow_succ 2 _]
    omega
  exact ⟨Nat.le_trans (show i≤2*i by omega) (legal b),legal b⟩

theorem linked (f : i<2^n) (g : j<2^n) (k : Nat) (c : Bool) (d : Tape) :
    Through (row n k i j c d) (reference n k i j c) (mark n k) :=
  coherent (ample f k).2 (ample g k).1 c _ (guard _ _ _)

theorem timingZero (e : i-Rear.cost j=0) (h : Rear.cost j≤i) (n k : Nat) :
    charge n k i j=rounds n k (j != 0) := by
  change pulses (size n k) (2*i) j=_
  unfold rounds pulses credit
  cases j <;> simp [Rear.cost] at e h ⊢ <;> omega

theorem within (f : i<2^n) (g : j<2^n) (h : Rear.cost j≤i) (k : Nat) (c : Bool) :
    let r := charge n k i j
    let y := reference n k i j c
    ∃q,123≤q ∧ q≤mark n k ∧ (q=mark n k ↔ i-Rear.cost j=0) ∧
      (i-Rear.cost j≠0 → q+10*k<mark n k) ∧
      Split (layer y (start r)) (cycle (j != 0).toNat) q := by
  have u : rank n k<rank n k+1 := Nat.lt_succ_self _
  have a : i-Rear.cost j<2^(rank n k) :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_of_lt_of_le f
      (Nat.pow_le_pow_right (by decide) (by unfold rank;omega)))
  have b : i-Rear.cost j<2^(rank n k+1) :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) (enough f k)
  have z := Join.release (enough f k) (enough g k) h u (by
    rw [Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b];exact id) c
  rw [Nat.mod_eq_of_lt a] at z
  obtain ⟨q,l,d,e,s⟩ := z
  refine ⟨q,l,d,e,?_,s⟩
  intro t
  let r := charge n k i j
  obtain ⟨m,v,w⟩ := Sweep.rank (r:=r)
    (by unfold r charge Sweep.total pulses bias;omega)
  unfold r charge at w
  rw [Sweep.low] at w
  cases m with
  | zero => omega
  | succ m =>
    have y : m+1≤n := by
      apply Decidable.byContradiction
      intro z
      have u := (masked h (show n≤rank n k+1 by unfold rank;omega) w).mp
        (monotone (by omega))
      rw [Nat.mod_eq_of_lt (by omega : i-Rear.cost j<2^n)] at u
      exact t u
    have p := monotone y
    have e0 := spacing n k
    have b0 : tap (m+1)<mark n k := by omega
    have a0 : Contrast.Live (Sweep.launch (rank n k+1) i j c)
        (Sweep.total (rank n k+1) i j) :=
      entered (ample f k).2 (ample g k).1 c (Nat.le_refl _)
    have d0 := Contrast.uncoupled w v
    unfold Contrast.Live at a0
    rw [←a0] at d0
    have x0 := s.only (Join.preserved d0 b0)
    omega

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep.Mark.Join.Gate
