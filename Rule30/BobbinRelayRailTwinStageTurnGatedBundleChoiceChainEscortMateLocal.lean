import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortMateProbe

/-!
Every local move advances physical time at subluminal or light speed. The two arms leave from a single common pin.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Mate
open Two.Residue (Machine)
open Balanced (scale beat)
open Flow.Paths (Point tap localStep)
open Spine (Growing)
open Two.Ray (Table)
open Dwell (Supported)

variable {d r : Nat}

def Valid (p : Point) := 0<p.1 ∧ localStep p

theorem parts (d k : Nat) (g : 0<r) : Valid (part d r k) := by
  refine ⟨?_,localPart ..⟩
  rw [part,Spine.formula]
  dsimp only;omega

theorem walls {a : Nat} (g : 0<r+a) : Valid (Flash.wall r a) := by
  refine ⟨?_,Balanced.localBeat ..⟩
  rw [Flash.wall,Spine.formula]
  dsimp only;omega

theorem leg (i : Fin 5) (d : Nat) (s : Bool) :
    Valid (runIn d s (value i)) ∧ Valid (again d s (value i)) ∧
    Valid (exitTo d s (value i)) ∧ Valid (retreat d s (value i)) := by
  have z := rates s (present i) d
  have := spacing s (present i)
  unfold runIn again exitTo retreat spread
  exact ⟨parts _ _ (by omega),parts _ _ (by omega),
    parts _ _ (by omega),parts _ _ (by omega)⟩

theorem depart : Flow.Paths.join Dwell.pin leave=GuardRun.gate ∧ Valid leave ∧ Valid beginRead := by
  unfold Flow.Paths.join Dwell.pin leave GuardRun.gate Valid beginRead localStep
  dsimp only
  exact ⟨rfl,⟨by omega,by omega⟩,by omega,by omega⟩

theorem speed (a : 0<d) (s b : Bool) (u : Mode) :
    Valid (table d s b u).2 := by
  cases u with
  | scan =>
    cases b
    · have := size a
      exact walls (r:=shift d s) (a:=load d) (by omega)
    exact depart.2.2
  | read i =>
    cases b
    · rw [table,if_neg (by decide)]
      split
      · rename_i y
        let k : Fin 5 := ⟨i.val+1,by omega⟩
        have := increasing (i:=i) (k:=k) (by dsimp [k];omega)
        exact walls (r:=value k-value i) (a:=0) (by omega)
      exact walls (r:=1) (a:=0) (by omega)
    exact (leg i d s).1
  | wait i =>
    cases b
    · exact (leg i d s).2.1
    exact (leg i d s).2.2.1
  | send i => exact (leg i d s).2.2.2

end Escort.Mate

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
