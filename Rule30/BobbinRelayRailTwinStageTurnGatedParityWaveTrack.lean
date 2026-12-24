import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveSync

/-!
Coordinates of the travelling gate and a bound on the finite input patch.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def rail (x : Row) (o : Int) (t : Nat) (d : Int) :=
  Rule30.run x t (o-↑t+d)
def west (x : Row) (o : Int) (t : Nat) : Tape := fun i => rail x o t (-↑i)

theorem tick (x : Row) (o : Int) (t : Nat) (d : Int) :
    rail x o (t+1) (d+2)=(rail x o t d ^^ (rail x o t (d+1) || rail x o t (d+2))) := by
  unfold rail
  rw [Rule30.run,Rule30.step]
  rw [show o-↑(t+1 : Nat)+(d+2)-1=o-↑t+d by omega,
      show o-↑(t+1 : Nat)+(d+2)=o-↑t+(d+1) by omega,
      show o-↑t+(d+1)+1=o-↑t+(d+2) by omega]

theorem shift (x : Row) (o : Int) (t : Nat) :
    west x o (t+1)=drift (west x o t) := by
  funext i
  have e := tick x o t (-↑(i+2 : Nat))
  rw [show -↑(i+2 : Nat)+2= -↑i by omega,
      show -↑(i+2 : Nat)+1= -↑(i+1 : Nat) by omega] at e
  exact e

theorem update (x : Row) (o : Int) (t : Nat) :
    rail x o (t+1) 1=(west x o t 1 ^^ (west x o t 0 || rail x o t 1)) := by
  simpa only [west,Nat.cast_one,Nat.cast_zero,Int.neg_zero,
    show (-1 : Int)+2=1 by decide,show (-1 : Int)+1=0 by decide]
    using tick x o t (-1)

theorem retreat {x : Row} {o : Int} {t j : Nat}
    (h : ∀i≥j, west x o t i=band t i) :
    ∀i≥j+48*t, x (o-↑i)=band 0 i := by
  induction t generalizing j with
  | zero =>
    intro i l
    have e := h i (by omega)
    simpa [west,rail,Rule30.run,sub_eq_add_neg] using e
  | succ t ih =>
    rw [shift] at h
    intro i l
    exact ih (backward h) i (by omega)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave
