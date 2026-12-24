import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixPattern

/-!
No nonlinear output on offset three would force one of two packet formats forever.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def Uniform (X : Four) (t : Nat) (m : Bool) :=
  ∀u v k,Packet (X u v) m (t+4*k)

variable {x : Arm} {X : Four} {p s t : Nat}

theorem classify (h : Sources X (8*p)) (g : Linear X Arm.b s) :
    ∃t,s≤t ∧ ∃m,Uniform X t m := by
  have q := h.2.1 false false
  rw [show 8*p=2*(4*p) by omega] at q
  obtain ⟨t,l,e⟩ := quiet (h.1 false false) q (s+8*p+1)
  rw [show 2*(4*p)=8*p by omega] at e
  refine ⟨t,by omega,delta (X false false) (8*p) (t+2),?_⟩
  intro u v k
  have w (i : Nat) : Nor.Anchor (X u v).b (8*p) (t+4*i) :=
    reset (h.1 u v) (h.2.1 u v) (by omega) ((every h g l u v i).trans e)
  have y := w (k+1)
  rw [show t+4*(k+1)=t+4*k+4 by omega] at y
  have a := packet (h.1 u v) (h.2.1 u v) (w k) y
  rw [show t+4*k+2=t+2+4*k by omega,every h g (show s+8*p+1≤t+2 by omega)] at a
  exact a

theorem pairs (u : ∀k,Packet x false (t+4*k)) (i : Nat) :
    Nor.Pair x.a x.b (t+2*i) := by
  have w := u (i/2)
  simp only [Packet,Pattern,Bool.false_eq_true,↓reduceIte] at w
  by_cases f : i%2=0
  · rw [show t+2*i=t+4*(i/2) by omega]
    exact w.1
  rw [show t+2*i=t+4*(i/2)+2 by omega]
  exact w.2

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix
