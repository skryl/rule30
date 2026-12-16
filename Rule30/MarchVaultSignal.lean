import Rule30.MarchVaultLaunch
import Rule30.TrackFrontSeal
import Rule30.TrackFrontAlarm

namespace Rule30.MovingReel.March.Vault
open Center.Reverse (word)
open ForwardLoom.Braid (view)
open Drive (Command Good Program West boot rest)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 3000000

open Rotor.Front.Pair.Compass.Queue.Flare (Base bit same tick)
open QueueVeto.FuseTrack.History (Spot Edge)
open QueueVeto.FuseLine (First pulse)
open Packet (Has evolve)
open Plan.Packed (join)
open ForwardLoom.Braid (view_run)

variable {z : Row} {a i q d : Int} {t L : Nat}

/-! A true answer already carries a committed front of charge 27. -/

theorem signal (b : Base z a 252) (w : word z a 13=target true) :
    Spot z (252-a) (a+5) ∧ TrackFront.mark z (252-a) (a+5)=27 := by
  have r (j : Nat) (l : j<13) : z (a+j)=(target true).testBit j := by
    rw [←w,Center.word_bit _ _ l]
  rw [Spot,Edge,TrackFront.mark,TrackFront.rate,show 252-a+(a+5)=257 by omega]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i l
    by_cases s : i<a
    · rw [b _ s];apply congrArg bit;omega
    have c : ∀j : Fin 5,(target true).testBit j.val=bit (252+↑j.val) := by decide +kernel
    let k : Fin 5 := ⟨(i-a).toNat,by omega⟩
    have p : (k.val:Int)=i-a := by unfold k;simp;omega
    rw [←show a+↑k.val=i by omega,r _ (by omega),c]
    apply congrArg bit;omega
  · rw [show a+5=a+↑(5:Nat) by omega,r _ (by decide)]
    decide +kernel
  rw [show a+5+1=a+↑(6:Nat) by omega,show a+5+2=a+↑(7:Nat) by omega,
    show a+5+3=a+↑(8:Nat) by omega,r _ (by decide),r _ (by decide),r _ (by decide)]
  decide +kernel

end Rule30.MovingReel.March.Vault
