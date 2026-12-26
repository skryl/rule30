import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetAssembly

/-!
Ten ticks load an independent target after either accumulator bit.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def loadFeed (w : Bool) : Feed :=
  fun i => let j := if w then 1 else 3
           (i==j, i==j || i==j+2)

def drive (p : Rack) (w : Bool) : Nat → Rack
  | 0 => p
  | j+1 => push (drive p w j) (loadFeed w j)

private theorem loadTable : ∀b w u v i j k,
    drive ⟨home b,⟨u,v,i,j⟩,k⟩ w 10=loaded b w := by
  decide +kernel

variable {x : Row} {o d : Int} {t : Nat} {b w : Bool}

theorem ready (h : block x o d t=home b) (a : Delivers x o d t (loadFeed w) 10) :
    cells x o d (t+10)=loaded b w := by
  have e (i : Nat) (l : i≤10) :
      cells x o d (t+i)=drive (cells x o d t) w i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [←Nat.add_assoc,next,ih (by omega),a _ (by omega),drive]
  rw [e 10 (Nat.le_refl _),cells,h]
  exact loadTable b w _ _ _ _ _

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary
