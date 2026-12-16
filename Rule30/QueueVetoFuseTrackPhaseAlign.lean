import Rule30.QueueVetoFuseTrackPhaseGuard

/-! Every power-of-two clock stride admits a phase-compatible
echo among the first 143 copies of every command. -/
namespace Rule30.QueueVeto.FuseTrack
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Flare (Base same inspect interior)
open Queue.Flare.Mill (slide slideRun)
open Queue.Fast (Clock)
open Queue.Binary (age body)
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Ruler (frame)
open TrackSignal
open Quick.Seven.Library.Steer.Back (repair restore)
set_option maxRecDepth 8192
set_option Elab.async false
namespace Phase
open Queue.Flare (bit)


theorem choose (d z : Nat) : ∃ k<143,(40*2^d)*k%143=z%143 := by
  induction d generalizing z with
  | zero =>
    refine ⟨(118*z)%143,by omega,?_⟩
    rw [Nat.pow_zero,Nat.mul_one];omega
  | succ d ih =>
    obtain ⟨k,l,u⟩ := ih (72*z)
    refine ⟨k,l,?_⟩
    rw [Nat.pow_succ,←Nat.mul_assoc,Nat.mul_right_comm]
    omega

variable {c : Clock} {j n d : Nat} {v : Word}

theorem align (a : c.E+n=age j v) (g : c.P=2^d) :
    ∃ k<143,Aligned c j n k := by
  let b := 40*(c.P*(2^(j+1)*(body v+3)))
  obtain ⟨k,l,u⟩ := choose (d+(j+2)) (182-b%143)
  refine ⟨k,l,?_⟩
  unfold Aligned
  rw [absolute a k,Nat.mul_add (2^(j+1)) (body v+3),Nat.mul_add c.P,
    Nat.mul_add 40,←Nat.mul_assoc (2^(j+1)),←Nat.pow_succ,
    ←Nat.mul_assoc c.P (2^(j+2)),←Nat.mul_assoc 40 (c.P*2^(j+2)),
    show c.P*2^(j+2)=2^(d+(j+2)) by rw [g,Nat.pow_add _ d (j+2)]]
  unfold b at u;omega

end Phase
end Rule30.QueueVeto.FuseTrack
