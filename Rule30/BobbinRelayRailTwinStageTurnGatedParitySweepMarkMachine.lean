import Rule30.BobbinRelayRailTwinStageTurnGatedParitySweepMarkMask

/-!
Full result. The initial marker depends on the queried width and is acquired by local observations.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep.Mark
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {n i j a : Nat}

theorem testMask (f : i<2^n) (g : j<2^n) (h : Rear.cost j≤i) (l : a≤n) (c : Bool) :
    Output (seedAt n i j a c) (endAt (Sweep.total n i j)) (j != 0) c
      (decide ((i-Rear.cost j)%2^a=0)) := by
  have u : 2*i<2^(n+1) := by rw [Nat.pow_succ];omega
  have v : j<2^(n+1) := by rw [Nat.pow_succ];omega
  have k : 123≤tap (a+1) := deep (by omega)
  have o : Contrast.Starts (seedAt n i j a c) (Sweep.total n i j) c :=
    starts (legal u) (legal v) c k
  unfold Contrast.Starts at o
  rw [Sweep.low] at o
  have b : Base (launch n i j c) := base (legal u) (legal v) c
  have z : Contrast.Live (launch n i j c) (Sweep.total n i j) :=
    entered (legal u) (legal v) c (Nat.le_refl _)
  obtain ⟨m,p,d⟩ := rank (r:=Sweep.total n i j) (by unfold Sweep.total pulses bias;omega)
  rw [Sweep.low] at d
  cases m with
  | zero => omega
  | succ m =>
    have e := compare b z (Contrast.uncoupled d p) k (deep p) (soon i j l)
    rw [decide_eq_decide.mpr (masked h l d)] at e
    refine ⟨o.1,o.2.2,?_⟩
    rw [o.2.1]
    exact ⟨_,e⟩

/-- Exact post-debit zero test with initially co-located heads. -/
theorem machine (f : i<2^n) (g : j<2^n) (h : Rear.cost j≤i) (c : Bool) :
    Output (seedAt n i j n c) (endAt (Sweep.total n i j)) (j != 0) c
      (decide (i-Rear.cost j=0)) := by
  have s := testMask f g h (Nat.le_refl n) c
  rw [Nat.mod_eq_of_lt (by omega : i-Rear.cost j<2^n)] at s
  exact s

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep.Mark
