import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainTagReaderHalt
import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainTagCompact
import Rule30.DoubleRelayBobbinTrackFixed

/-!
Use the full or compact generator at the new port. Both exteriors
are all zero. First-step tape, second command and two-step halt
are observed on one orbit of the raw Rule 30 row.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Tag

namespace Reader

open Rule30.DoubleRelay.Bobbin

variable {p : CTS.Program}

def initial (r : Fin p.size) (b : Bool) (w : List Bool) :=
  physical p (input (p:=p) r b (inv w)) (sizeAt (p:=p) r b (inv w))
    (Reread.bias (extent p (inv w).length)) w.length
def base (p : CTS.Program) (l : Nat) := bias p (Reread.bias (extent p l)) l

theorem outputs (r : Fin p.size) (b : Bool) (w : List Bool) :
    let x := initial (p:=p) r b w
    let s := CTS.next (p:=p) ⟨r,b::w⟩
    (∀m,x (-↑(3+m : Nat))=false) ∧
    (∀z>↑(edge p (sizeAt (p:=p) r b (inv w)) w.length+407 : Nat),x z=false) ∧
    Signal x (base p w.length) s := by
  have h := computed (p:=p) r b w (load (p:=p) r b (inv w))
  refine ⟨(exposed h).1,(exposed h).2,?_⟩
  rw [initial,physical,base,show (inv w).length=w.length by simp [inv]]
  have e := signal h
  rw [show (inv w).length=w.length by simp [inv]] at e
  exact e

def small (r : Fin p.size) (b : Bool) :=
  physical p (leanInput (p:=p) r b) (Reread.depthAt p.size 0) (smallBias (p:=p) r) 0

theorem compact (r : Fin p.size) (b : Bool) :
    let x := small (p:=p) r b
    Signal x (bias p (smallBias (p:=p) r) 0) (CTS.next (p:=p) ⟨r,[b]⟩) :=
  signal (computed (p:=p) r b [] (single (p:=p) r b))

theorem fixed (r : Fin Track.Fixed.source.size) (b : Bool) (w : List Bool) :
    let p := Track.Fixed.source
    let s := CTS.next (p:=p) ⟨r,b::w⟩
    let y := initial (p:=p) r b w
    let B := base p w.length
    (bit y B 1=false ↔ CTS.halted s) ∧
    (stop2 y B=true ↔ CTS.halted (CTS.next s)) ∧
    ∀c v,s.tape=c::v →
      (∀a<code v,waiting y B a=true ∧ fire y B a=false) ∧
      waiting y B (code v)=false ∧ fire y B (code v)=writes p s.phase c := by
  have h := (outputs (p:=Track.Fixed.source) r b w).2.2
  exact ⟨h.first,h.second,h.decision⟩

end Reader

end Tag

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
