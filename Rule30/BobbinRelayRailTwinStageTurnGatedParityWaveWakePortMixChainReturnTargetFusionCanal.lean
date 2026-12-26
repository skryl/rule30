import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionSlit

/-!
A uniform synchronization bound through the deepest address after a single extra guard. The hidden phase at the guard need not be known.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Long.Spread

variable {x : Row} {o d : Int} {t m w i k : Nat} {u v : Bool}

theorem extend (g : VerifiedWord w) (q : Prefix x o d t m w)
    (p : Delivers x o d t clock (40*k)) (r : width≤m) (s : m+k≤size)
    (l : m+k≤guardBit ∨ guardBit<m) :
    Prefix x o d (t+40*k) (m+k) w := by
  induction k with
  | zero => exact q
  | succ k ih =>
    have z := ih (fun j e => p j (by omega)) (by omega) (by omega)
    have a : Delivers x o d (t+40*k) clock 40 := by
      rw [show 40*k=20*(2*k) by omega]
      exact offset p _ _ (by omega)
    rw [Nat.mul_succ,←Nat.add_assoc]
    exact grow (m:=m+k) g z a (by omega) (by omega) (by omega)

theorem reach (g : VerifiedWord w) (q : Prefix x o d t width w)
    (p : Delivers x o d t clock (40*size)) :
    ∃j,j≤2*size ∧ Prefix x o d (t+20*j) size w := by
  have a : width≤guardBit := by decide
  have b : guardBit<size := by decide
  let r := guardBit-width
  let s := size-(guardBit+1)
  have h := extend (k:=r) g q (fun j l => p j (by unfold r at *;omega)) (by omega)
    (by unfold r;omega) (by unfold r;omega)
  rw [show width+r=guardBit by unfold r;omega] at h
  have z : Delivers x o d (t+40*r) clock 40 := by
    rw [show 40*r=20*(2*r) by omega]
    exact offset p _ _ (by unfold r;omega)
  obtain ⟨i,lo,hi,h'⟩ := align g h z
  rw [show t+40*r+20*i=t+20*(2*r+i) by omega] at h'
  have y := extend (k:=s) g h' (offset p (2*r+i) _ (by unfold s r;omega))
    (by omega) (by unfold s;omega) (by omega)
  rw [show guardBit+1+s=size by unfold s;omega,
    show t+20*(2*r+i)+40*s=t+20*(2*r+i+2*s) by omega] at y
  exact ⟨_,by unfold r s;omega,y⟩

theorem zero (q : Fits x o d t 27 (record u v))
    (p : Delivers x o d t clock (5*number u v)) :
    Fits x o d (t+5*number u v) 27 (record false false) := by
  obtain ⟨a,b,e,r⟩ := countdown q p
  have eq : a=false ∧ b=false := by
    cases u <;> cases v <;> cases a <;> cases b <;>
      first | exact ⟨rfl,rfl⟩ | contradiction
  rw [eq.1,eq.2] at r
  exact r

theorem ready (g : VerifiedWord w) (q : Fits x o d t 27 (record u v))
    (p : Delivers x o d t clock (5*(3+4*6153+8*size))) :
    ∃j,j≤3+4*6153+8*size ∧ Prefix x o d (t+5*j) size w := by
  let i := number u v
  have l : i≤3 := by unfold i;cases u <;> cases v <;> decide
  have z := zero q (fun j e => p j (by unfold i at l;omega))
  have a : Delivers x o d (t+5*i) clock (20*(6153+2*size)) := by
    intro j h
    rw [Nat.add_assoc,p _ (by omega),clock,clock,show (5*i+j)%5=j%5 by omega]
  have s := charged (k:=6153) z (fun j e => a j (by omega)) (by decide)
  have h : Prefix x o d (t+5*i+20*6153) width w := by
    intro j e
    have V := congrArg (fun n : Nat => n.testBit j) g.1
    dsimp only at V
    rw [Nat.testBit_mod_two_pow,decide_eq_true e,Bool.true_and] at V
    exact (s j e).trans V.symm
  obtain ⟨j,e,H⟩ := reach g h (offset a 6153 _ (by omega))
  rw [show t+5*i+20*6153+20*j=t+5*(i+4*6153+4*j) by omega] at H
  exact ⟨_,by omega,H⟩

end Long.Spread

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
