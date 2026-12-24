import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakeWriteRound

/-!
An arbitrarily late four-visit round for every adjacent pair of generated taps, with every lane below the first tap preserved on all four visits.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Write
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def linked (x : Row) (o : Int) (T m t : Nat) :=
  let p := period m
  let i := address x o T m
  let d := address x o T (m+1)
  Round x o i d t p ∧
  (∀q<i,∀j≤3, rail x o (t+j*p) q=rail x o t q)

variable {x : Row} {o : Int} {t T : Nat}

theorem every (h : Drifted x o T) (m : Nat) (l : since x o T (m+2)≤t) :
    ∃s,t≤s ∧ s<t+2*period m ∧ linked x o T m s := by
  have a := ready l m (by omega)
  have b := ready l (m+1) (by omega)
  have q := (taps h (m+1)).2.2.2
  rw [twice] at q
  unfold readyAt at b
  rw [twice] at b
  obtain ⟨r,u,v,g⟩ := round (taps h m).2.2.2 q a b
  refine ⟨r,u,v,g,?_⟩
  intro i k j _
  rw [Nat.mul_comm j (period m)]
  exact multiple ((taps h m).2.2.1 i k) j r (Nat.le_trans a u)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Write
