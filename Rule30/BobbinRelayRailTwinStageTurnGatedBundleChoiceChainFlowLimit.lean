import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowResult

/-! The program is still in the external trajectories. Equal-length programs with opposite answers can use exactly the same initial row. This rules out an orbit-only alarm on these direct seeds. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
open RingScan Carry Shadow.Control Counter Growth Orbit Divide
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

namespace Relay
open Paths Two.Residue

theorem sameLength {p q : Two.CM.Table} (e : p.length=q.length) (s : Two.CM.State) :
    seed p s=seed q s := by
  change machine (Two.Residue.radix p.length) (mark p.length
      (min s.pc p.length+(p.length+1)*Two.Prime.pack s.x s.y))=
    machine (Two.Residue.radix q.length) (mark q.length
      (min s.pc q.length+(q.length+1)*Two.Prime.pack s.x s.y))
  rw [e]

def falling : Two.CM.Table := [.incX,.incX,.incX]
def zeroStart : Two.CM.State := ⟨0,0,0⟩

theorem finishes : Two.CM.Terminates falling zeroStart := by
  apply Two.CM.Terminates.go (by change 0<3;decide)
  apply Two.CM.Terminates.go (by change 1<3;decide)
  apply Two.CM.Terminates.go (by change 2<3;decide)
  apply Two.CM.Terminates.stop
  change 3≤3
  decide

theorem loops : ¬Two.CM.Terminates Two.CM.example3 zeroStart := by
  rw [zeroStart,Two.CM.example3_result]
  omega

theorem opposite :
    let x := seed falling zeroStart
    x=seed Two.CM.example3 zeroStart ∧
    detects x (observer falling) ∧ ¬detects x (observer Two.CM.example3) := by
  have e : seed falling zeroStart=seed Two.CM.example3 zeroStart := sameLength rfl _
  refine ⟨e,(Relay.exact ..).mpr finishes,?_⟩
  rw [e,observer,Relay.exact]
  exact loops

theorem noUniform (D : Row → Prop) :
    ¬∀p s,D (seed p s) ↔ Two.CM.Terminates p s := by
  intro h
  have v := (h _ _).mpr finishes
  rw [sameLength (p:=falling) (q:=Two.CM.example3) rfl] at v
  exact loops ((h ..).mp v)

end Relay

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
