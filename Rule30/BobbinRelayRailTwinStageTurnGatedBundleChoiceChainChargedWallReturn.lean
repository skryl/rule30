import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedWallCells

/-! A whole number of revolutions and a delay of pulses translate the entire comparison field. In particular it is already positioned for the next return. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Charged.Frontier
open Two.Residue Tag.Return.Needle
open Flow.Paths (Point tap)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

variable {M : Machine} {G i a r z : Nat}

def away (b : Point → Bool) (p : Point) : Point → Bool :=
  fun q => b (Flow.Paths.join p q)

theorem phaseShift (h : z+factor G*a=factor G*i+G*r) (t : Nat) :
    phase G i (30840*(G*r)+15*z+t)=phase G a t+duration G*↑r := by
  rw [phase,phase,duration,Int.mul_assoc]
  rw [show (↑G: Int)*↑r=↑(G*r:Nat) from rfl]
  omega

theorem afterPeriods (h : Fits M G) (u : (2*M.d) ∣ r)
    (v : z+factor G*a=factor G*i+G*r) :
    away (sample M G i) (stamp G r z)=sample M G a := by
  have p (t : Nat) :
      path M G (phase G a t+duration G*↑r)=
        path M G (phase G a t)+↑(45279*(G*r):Nat) := by
    have e : (↑r:Int)*widthRay G=↑(45279*(G*r):Nat) := by
      rw [Int.mul_comm,widthRay,Int.mul_assoc]
      simp
    rw [←e]
    obtain ⟨k,rfl⟩ := u
    exact shift h _ (↑k)
  funext q
  apply Bool.eq_iff_iff.mpr
  dsimp only [away,sample,stamp,Flow.Paths.join]
  rw [decide_eq_true_eq,decide_eq_true_eq,phaseShift v,p]
  omega

theorem rearmed (h : Fits M G) (i a : Nat) :
    away (sample M G i) (endpoint G M.d i a)=sample M G a :=
  afterPeriods h ⟨_,aligned M.pos _ _⟩ (solvent (positive h) M.pos _ _)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Charged.Frontier
