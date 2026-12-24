import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakeWriteParity

/-!
A Boolean table with an odd number of highs cannot agree on both sides of every pair of a fixed-point-free involution.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Write
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def Paired (f : Nat → Nat) (n : Nat) :=
  ∀i<n,f i<n ∧ f i≠i ∧ f (f i)=i

theorem even {f : Nat → Nat} {n : Nat} (a : Paired f n) (g : Nat → Bool)
    (e : ∀i<n,g (f i)=g i) : parity g n=false := by
  let w := fun i j => if i<j ∧ f i=j then g i else false
  have k (i : Nat) (l : i<n) :
      g i=(parity (w i) n ^^ parity (fun j => w j i) n) := by
    obtain ⟨u,v,z⟩ := a i l
    have r : parity (w i) n=w i (f i) := by
      apply single u
      intro j _ t
      exact if_neg (fun h => t h.2.symm)
    have c : parity (fun j => w j i) n=w (f i) i := by
      apply single u
      intro j p t
      apply if_neg
      intro h
      have m := (a j p).2.2
      rw [h.2] at m
      exact t m.symm
    rw [r,c]
    by_cases b : i<f i
    · simp [w,b,show ¬f i<i by omega]
    simp [w,b,show f i<i by omega,z,e i l]
  have y : parity g n=
      parity (fun i => parity (w i) n ^^ parity (fun j => w j i) n) n := agrees k
  rw [y,combine,swap w,Bool.xor_self]

theorem sensitive {f : Nat → Nat} {n : Nat} (a : Paired f n)
    {g : Nat → Bool} (h : parity g n=true) :
    ∃i<n,g (f i)≠g i := by
  apply Classical.byContradiction
  intro e
  have b := even a g (fun i u => Classical.byContradiction (fun z => e ⟨i,u,z⟩))
  rw [b] at h
  contradiction

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Write
