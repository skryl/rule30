import Rule30.BobbinRelayRailTwinStageTurnGatedParitySweepEven

/-!
A physical trailing-zero search with two successive local events and bounded probe motion.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

theorem increasing {m n : Nat} : tap m≤tap n ↔ m≤n := by
  refine ⟨?_,monotone⟩
  intro h
  apply Nat.le_of_not_gt
  intro l
  exact Nat.not_le_of_lt (rising n) (Nat.le_trans (monotone l) h)

/-- Front input is doubled, rear input is ordinary. At the first alert
the rear test is explicit, and the second local alert selects the least
set digit of the changed count when positive. Zero means that an external
width threshold was reached. The scan itself uses no such threshold. -/
theorem machine {n i j : Nat} (a : i<2^n) (b : j<2^n)
    (h : Rear.cost j≤i) (c : Bool) :
    let x := launch n i j c
    let p := j != 0
    let t := endAt (total n i j)
    let z := cursor x t
    Head.Front x (-951) t p c ∧ z=site t (Head.front p) ∧
    Return x t z (Head.waitTicks p c) ∧
      ∃m,Visit x t z p (m+1) ∧
        (tap (n+1)≤tap (m+1) ↔ i-Rear.cost j=0) ∧
        (i-Rear.cost j≠0 → Contrast.Digit m (i-Rear.cost j) 0) := by
  have u : 2*i<2^(n+1) := by rw [Nat.pow_succ];omega
  have v : j<2^(n+1) := by rw [Nat.pow_succ];omega
  have r := reaches (legal u) (legal v) c
  change Contrast.Starts (launch n i j c) (total n i j) c ∧
    ∃m,1≤m ∧ Contrast.Digit m (total n i j) (odd (total n i j)).toNat ∧
       Visit (launch n i j c) (endAt (total n i j))
         (cursor (launch n i j c) (endAt (total n i j))) (odd (total n i j)) m at r
  unfold Contrast.Starts at r
  rw [low] at r
  obtain ⟨⟨f,g,z⟩,m,l,d,e⟩ := r
  cases m with
  | zero => omega
  | succ m =>
    have w := zeroTest a h d
    refine ⟨f,g,z,m,e,?_,?_⟩
    · rw [increasing,Nat.succ_le_succ_iff]
      exact w.1
    exact fun t => w.2 (Nat.lt_of_not_ge (fun k => t (w.1.mp k)))

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep
