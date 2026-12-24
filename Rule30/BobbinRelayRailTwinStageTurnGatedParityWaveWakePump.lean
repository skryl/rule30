import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakeCode

/-!
A repeated temporal word at two positions in a settled strip forces agreement all the way back to the western boundary.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {x : Row} {o d e : Int} {t p : Nat}

def Match (x : Row) (o : Int) (t : Nat) (d e : Int) :=
  ∀s≥t,lane x o s d=lane x o s e

def Recurs (x : Row) (o : Int) (t p : Nat) (d : Int) :=
  Regular x o d t p ∧ Regular x o (d+1) t p

theorem copy (a : Recurs x o t p d) (s : Nat) (l : t≤s) :
    lane x o (s+p) d=lane x o s d := by
  rw [lane,lane,a.1 s l,a.2 s l]

theorem matched (a : Recurs x o t p d) (b : Recurs x o t p e) (l : 0<p)
    (h : ∀r<p,lane x o (t+r) d=lane x o (t+r) e) :
    Match x o t d e := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro u
    by_cases g : s<t+p
    · have v := h (s-t) (by omega)
      rwa [Nat.add_sub_of_le u] at v
    have r := copy a (s-p) (by omega)
    have k := copy b (s-p) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at r k
    rw [r,k]
    exact ih (s-p) (by omega) (by omega)

theorem previous (h : Match x o t (d+1) (e+1)) : Match x o t d e := by
  intro s u
  have k := h s u
  have j := h (s+1) (by omega)
  rw [lane,lane,show d+1+1=d+2 by omega,show e+1+1=e+2 by omega] at k j
  have c := congrArg Prod.snd j
  change rail _ _ _ (d+2)=rail _ _ _ (e+2) at c
  have a : rail x o s (d+1)=rail x o s (e+1) := congrArg Prod.fst k
  have b : rail x o s (d+2)=rail x o s (e+2) := congrArg Prod.snd k
  rw [tick,tick,a,b] at c
  rw [lane,lane,a,Bool.xor_left_inj.mp c]

theorem slide (h : Match x o t d e) (n : Nat) :
    Match x o t (d-↑n) (e-↑n) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    apply previous
    rw [show d-↑(n+1 : Nat)+1=d-↑n by omega,show e-↑(n+1 : Nat)+1=e-↑n by omega]
    exact ih

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake
