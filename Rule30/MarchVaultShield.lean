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

/-! A silent answer enters an absorbing shield after four ticks.
All cells east of the contact word remain unrestricted. -/

theorem untouched (h : ∀j<d, z j=bit (q+j)) (t : Nat) (l : i+↑t<d) :
    run z t i=bit (q+39*↑t+i) := by
  induction t generalizing i with
  | zero => simpa [run] using h i (by omega)
  | succ t ih =>
    rw [run,step,ih (by omega),ih (by omega),ih (by omega),
      show q+39*↑t+(i-1)=q+39*↑t+i-1 by omega,
      show q+39*↑t+(i+1)=q+39*↑t+i+1 by omega,tick]
    apply congrArg bit;omega

theorem shield (b : Base z a 252) (w : word z a 13=target false) :
    TrackFront.Seal (run z 4) (a+2) := by
  have g : Has z (a-8) 8 0x10 := by
    have c : ∀j : Fin 8,(0x10:Nat).testBit j.val=bit (244+↑j.val) := by decide +kernel
    intro j l
    rw [c ⟨j,l⟩,b _ (by omega)];dsimp only;apply congrArg bit;omega
  have h : Has z (a-8+↑(8:Nat)) 13 (target false) := by
    intro j l
    rw [show a-8+↑(8:Nat)=a by omega,←w,Center.word_bit _ _ l]
  have r := (g.append h).after (m:=10) 4 (by decide)
  let u := evolve (join 1 8 0x10 (target false)) 4
  have v : Has (run z 4) (a-4) 10 u := by
    rw [show a-4=a-8+↑(4:Nat) by omega]
    exact r
  constructor
  · intro j l
    by_cases s : j<a-4
    · have f : ∀i<a,z i=bit (252-a+i) := by
        intro i e;rw [b _ e];apply congrArg bit;omega
      rw [untouched f 4 (by omega)]
      exact same (by omega)
    have c : ∀i : Fin 6,u.testBit i.val=bit (118+↑i.val) := by unfold u;decide +kernel
    let k : Fin 6 := ⟨(j-(a-4)).toNat,by omega⟩
    have p : (k.val:Int)=j-(a-4) := by unfold k;simp;omega
    rw [←show a-4+↑k.val=j by omega,←v _ (by omega),c]
    apply congrArg bit;omega
  left
  have c : ∀i : Fin 4,u.testBit (6+i.val)=(8:Nat).testBit i.val := by unfold u;decide +kernel
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases s : j<4
  · rw [Center.word_bit _ _ s,←show a-4+↑(6+j:Nat)=a+2+↑j by omega,
      ←v _ (by omega),c ⟨j,s⟩]
  rw [Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le (Center.Reverse.short ..) (Nat.pow_le_pow_right (by decide) (by omega))),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 8<2^4 by decide)
      (Nat.pow_le_pow_right (by decide) (by omega)))]

end Rule30.MovingReel.March.Vault
