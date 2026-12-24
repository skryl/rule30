import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnInstall

/-!
The recovered bit drives a distinct resident NOR indefinitely. Two writes erase any prior state.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {x y : Row} {z o d : Int} {T U t n p s : Nat} {b : Bool}

/-- Across a transition b,!b at the tap, two successive physical
NOR writes leave !b irrespective of the previous NOR state. -/
theorem echo (a : Toggle y z d t p) (l : t+p+1≤s) (u : rail y z s d=b)
    (v : rail y z (s+1) d=(!b)) : rail y z (s+3) (d+3)=(!b) := by
  have m := Nor.reset a (s+1) (by unfold Nor.prime;omega)
  have r := Nor.reset a (s+1+1) (by unfold Nor.prime;omega)
  unfold Nor.lane at m r
  rw [r,m,Write.Face.copied a (by omega),Write.Face.copied a (by omega),u,v]
  cases b <;> cases rail y z (s+1) (d+3) <;> rfl

def Echo (y : Row) (z d : Int) (t p : Nat) (b : Bool) :=
  ∀j,
    let s := t+(p+p)*(j+1)
    rail y z (s+3) (d+3)=(!b) ∧ rail y z (s+p+3) (d+3)=b

theorem recurring (a : Toggle y z d t p) (l : 0<p)
    (u : rail y z t d=b) (v : rail y z (t+1) d=(!b)) :
    Echo y z d t p b := by
  have g : Toggle y z d (t+1) p := fun _ k => a _ (by omega)
  intro j s
  have e := recall a u (j+1)
  have q := recall g v (j+1)
  rw [show t+1+(p+p)*(j+1)=s+1 by unfold s;omega,
    show s+1+p=s+p+1 by omega] at q
  have h : t+p+1≤s := by unfold s;rw [Nat.mul_succ];omega
  exact ⟨echo a h e.1 q.1,(echo a (show t+p+1≤s+p by omega) e.2 q.2).trans (Bool.not_not b)⟩

theorem replayed (h : Drifted x o T) (q : Landing x o T n U)
    (g : Stored y x z o t U T n b) :
    Echo y z (address x o T n) t (period n) b := by
  have a := free h q.1 g.1.2.1
  have u := g.1.2.2
  have w := (g.1.2.1.1 (↑(address x o T n)-2) (by omega)).trans q.2.2.2.1
  apply recurring a (Nat.pow_pos (by decide)) u
  rw [(Write.actual (a t (Nat.le_refl _)).2).2.2.2,w,u,Bool.true_xor]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return
