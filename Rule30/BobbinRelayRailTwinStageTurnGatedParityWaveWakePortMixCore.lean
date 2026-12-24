import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixWide

/-!
Once the small block receives a high symbol it computes literal NAND on consecutive incoming blocks.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

theorem enter (v : Nine) (w : thin v=true) (a b : Bool) :
    sweep (sweep (sweep v true) a) b=core a b := by
  have q : ∀d i j k a b : Bool,
      sweep (sweep (sweep (small d i j k) true) a) b=core a b := by
    decide +kernel
  rw [unpack v w]
  exact q _ _ _ _ _ _

theorem update (a b c : Bool) :
    sweep (core a b) c=core b c := by
  revert a b c
  decide +kernel

theorem nand (a b c : Bool) :
    (middle (core a b) c).k=(!(a && b)) := by
  revert a b c
  decide +kernel

variable {x : Arm} {t : Nat}

theorem motion (r : Runs x) (w : Packet x true t) :
    x.rest (t+4)=sweep (x.rest t) (x.a t) ∧
    high x (t+2)=(middle (x.rest t) (x.a t)).k := by
  simp only [Packet,Pattern,↓reduceIte] at w
  obtain ⟨u,v,y,z,b,c,d⟩ := w
  rw [high,r.2 (t+3),r.2 (t+2),r.2 (t+1),r.2 t,u,v,y,z,b,c,d]
  exact ⟨rfl,rfl⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix
