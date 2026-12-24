import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakeWords

/-!
An empty gate list starts the disturbed half-line exactly on a changed zero. Other lists use the actual gate result relative to the background phase.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

set_option maxHeartbeats 1800000

def source (N i j : Nat) (c : Bool) (ws : List Cmd) :=
  Drifted (launch N i j c ws) (origin N) (release N+ws.length)

variable {N i j : Nat}

theorem driven (u : i≤N) (v : j≤N) (h : Rear.cost j≤i) (c : Bool) (ws : List Cmd) :
    source N i j c ws ↔ answer i j ws≠band (release N+ws.length) 27 := by
  obtain ⟨a,b⟩ := runTo (starts u v h c ws)
  rw [firing u v h c] at a
  unfold source Drifted answer
  rw [a]
  exact ⟨And.right,fun q => ⟨b,q⟩⟩

theorem outer {t : Nat} (a : t%2=0) : band t 27=true := by
  have f : ∀v : Fin 4, v.val%2=0 → band v.val 27=true := by decide +kernel
  rw [phase]
  exact f ⟨t%4,by omega⟩ (by dsimp only;omega)

theorem background (N : Nat) : band (release N) 27=true := by
  apply outer
  have z : release N=2*(5234+344085*N) := by unfold release Bank.start base bias;omega
  rw [z,Nat.mul_mod_right]

theorem zero (u : i≤N) (v : j≤N) (h : Rear.cost j≤i) (c : Bool) :
    source N i j c [] ↔ i-Rear.cost j=0 := by
  rw [driven u v h c, List.length_nil,Nat.add_zero,background,answer,fold]
  generalize i-Rear.cost j=k
  cases k <;> simp

theorem drivenBit (v : j≤N) (l : j≠0) (c : Bool) : source N 1 j c [] :=
  by
    have a : Rear.cost j=1 := by unfold Rear.cost;rw [bne_iff_ne.mpr l];rfl
    have b : 1≤N := by omega
    exact (zero (i:=1) (j:=j) b v (by omega) c).mpr (by omega)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake
