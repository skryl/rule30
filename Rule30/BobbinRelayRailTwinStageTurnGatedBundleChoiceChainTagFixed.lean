import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainTagRun
import Rule30.DoubleRelayBobbinTrackFixed

/-!
A single halt sample and full unary output for one step of the
fixed eight-rule source, with a finite input interval and periodic
backgrounds shared by all phases and heads.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Tag

open Rule30.DoubleRelay.Bobbin

variable {p : CTS.Program}

def zone (p : CTS.Program) (l : Nat) :=
  let d := degree p
  let k := limit p l
  let bank := Divide.Table.program (payment p l) (rotate p) d
  Divide.edge (Reread.budget (extent p l)) d k + Divide.Table.width bank +
    span (p.size-1+1)*(p.size-1) + 407

theorem common (r : Fin p.size) (b : Bool) (w : List Bool) :
    let x := initial (p:=p) r b w
    (∀m t, x (-↑(1543+1687*m+t : Nat))=Repeat.unscan Double.phase material t) ∧
    (∀z>↑(zone p w.length),x z=false) := by
  have c := Divide.Table.shared (command (p:=p) r b w) (p.size-1)
  refine ⟨c.1,fun z l => c.2.1 z ?_⟩
  have u : seedRear (p:=p) r b w≤extent p w.length := by
    unfold seedRear Divide.encode extent;omega
  have t := (Reread.sized (Nat.zero_le _) u).1
  dsimp only [zone,Divide.edge] at l
  unfold Divide.edge edgeAt Divide.Table.last Divide.edge sizeAt
  omega

theorem eight (e : p.size=8) (r : Fin p.size) (b : Bool) (w : List Bool) :
    let s : CTS.Config p := ⟨r,b::w⟩
    let t := 27133+15*baseAt p w.length
    Rule30.run (initial (p:=p) r b w) t (↑t+235643)=false ↔ CTS.halted (CTS.next s) := by
  have h := halt (p:=p) r b w
  unfold bit Divide.Table.mark at h
  have g : Divide.countTime (baseAt p w.length) (p.size-1) 0 1=27133+15*baseAt p w.length := by
    rw [Divide.countTime,Divide.count,Nat.mul_zero,Nat.add_zero,e]
    change 28+15*(baseAt p w.length+1)+27090=_
    omega
  rw [g,e] at h
  dsimp only at h ⊢
  rw [show (↑(27133+15*baseAt p w.length : Nat):Int)+
    ↑(span (8-1+1)*(8-1) : Nat)+408=↑(27133+15*baseAt p w.length : Nat)+235643 by
      unfold span;omega] at h
  exact h

/-- The published fixed eight-rule source, at an arbitrary nonempty
configuration. This statement is about one step. -/
theorem fixed (r : Fin Track.Fixed.source.size) (b : Bool) (w : List Bool) :
    let p := Track.Fixed.source
    let s : CTS.Config p := ⟨r,b::w⟩
    let x := initial (p:=p) r b w
    let t := 27133+15*baseAt p w.length
    (∀q≤number (CTS.next s).tape,bit x p w.length q=(q != number (CTS.next s).tape)) ∧
    (∀q<8,phaseBit x p q=true ↔ (CTS.next s).phase.val=q) ∧
    (Rule30.run x t (↑t+235643)=false ↔ CTS.halted (CTS.next s)) := by
  have h := observations (p:=Track.Fixed.source) r b w
  exact ⟨h.1,h.2,eight Track.Fixed.eight r b w⟩

end Tag

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
