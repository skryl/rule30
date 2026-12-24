import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixBound

/-!
Every fixed output phase repeats at a bounded, input-independent stride.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {x y : Row} {o z : Int} {T t n N d s r : Nat}

theorem free (h : Drifted x o T) (l : since x o T (n+1)≤s)
    (g : Joined y x z o t s T n) : Toggle y z (address x o T n) t (period n) := by
  have q := ready l n (Nat.lt_succ_self _)
  have v : Toggle x o (address x o T n) s (period n) :=
    fun _ w => (taps h n).2.2.2 _ (Nat.le_trans q w)
  let a := rail x o s (address x o T n)
  let b := rail y z t (address x o T n)
  have e : b=(a ^^ (a ^^ b)) := by cases a <;> cases b <;> rfl
  exact toggled v g.1 (follows v g.1 e)

theorem cycle (h : Drifted x o T) (l : 1≤N) (u : Which d) (r : Nat)
    (c : Bool) (w : Tape) (b : Bool) :
    Nor.Cycle (fun m => bit x o T n N r c d m w b) (2048*period n) (2048*period n) := by
  have a := loaded h l (fits b l) (cost b) n r w c
  have g := free h (current x o T n N r w).1 a.2.1
  have y := periodic g (Nat.pow_pos (by decide)) u
  intro m e
  dsimp only [bit]
  rw [←Nat.add_assoc]
  exact y _ (by omega)

theorem reduce {a : Tape} {p : Nat} (h : Nor.Cycle a p p)
    (l : p≤t) (k : Nat) : a (p+(t-p)%p+p*k)=a t := by
  have w := Nor.lookup h (show p≤p+(t-p)%p by omega) ((t-p)/p)
  rw [Nat.add_assoc,Nat.mod_add_div,Nat.add_sub_of_le l] at w
  exact (Nor.lookup h (show p≤p+(t-p)%p by omega) k).trans w.symm

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix
