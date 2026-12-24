import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainTagReturnResult
import Rule30.DoubleRelayBobbinTrackFixed

/-!
Apply both commands to the fixed eight-rule source on one physical
row. The periodic side of the row depends only on the source and
input length, including when the length changes during execution.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Tag

namespace Return
open Flow

open Rule30.DoubleRelay.Bobbin
variable {p : CTS.Program}

def extent (p : CTS.Program) (L : Nat) := bound p (range p L) L+degree p
def launch (r : Fin p.size) (b : Bool) (w : List Bool) :=
  Reread.exactTape (extent p w.length) 0 (seedAt (p:=p) (range p w.length) r b w)
def nAt (r : Fin p.size) (b : Bool) (w : List Bool) :=
  Reread.sizeAt (extent p w.length) 0 (seedAt (p:=p) (range p w.length) r b w)
def startAt (r : Fin p.size) (b : Bool) (w : List Bool) :=
  bank p (launch (p:=p) r b w) (nAt (p:=p) r b w) (range p w.length) w.length
def endAt (r : Fin p.size) (b : Bool) (w : List Bool) :=
  edge p (nAt (p:=p) r b w) (range p w.length) w.length
def base (p : CTS.Program) (L : Nat) :=
  bias p (Reread.bias (extent p L)) (range p L) L
def initial (r : Fin p.size) (b : Bool) (w : List Bool) :=
  original (startAt (p:=p) r b w) (endAt (p:=p) r b w) (program p w.length)

theorem load (r : Fin p.size) (b : Bool) (w : List Bool) :
    let G := range p w.length
    Supports (startAt (p:=p) r b w) (endAt (p:=p) r b w) (base p w.length)
      (dividend G (radix p) (address (p:=p) r b w)) 0 := by
  apply delivered (p:=p) (range p w.length) r b w
  apply Chain.square (Nat.zero_le _)
  unfold seedAt Divide.encode extent
  omega

theorem common (r : Fin p.size) (b : Bool) (w : List Bool) :
    let x := initial (p:=p) r b w
    let u := program p w.length
    let l := period (range p w.length) (width p)
    (∀z>↑(endAt (p:=p) r b w+407 : Nat),x z=false) ∧
    (∀z : Nat,x (407-↑z)=Flow.film u 0 z) ∧ 0<l ∧
    (∀z,x (407-↑(l+z : Nat))=x (407-↑z)) := by
  refine ⟨east _ _ _,west _ _ _,existsPeriod (legal _ _) (wide _),?_⟩
  intro z
  rw [initial,west,west]
  exact periodic (legal _ _) (wide _) z

theorem stepsTwo (r : Fin p.size) (b : Bool) (w : List Bool) :
    let x := initial (p:=p) r b w
    let G := range p w.length
    let B := base p w.length
    let y := CTS.next (p:=p) ⟨r,b::w⟩
    trigger x B G (radix p) (address (p:=p) r b w) ∧
    ∀k,trigger x B G (radix p) k → Complete x B G w.length k y :=
  result (p:=p) r b w (load (p:=p) r b w)

/-- Two steps including the second append. All offsets from the
trigger are determined by its slot index and program parameters. -/
theorem fixed (r : Fin Track.Fixed.source.size) (b : Bool) (w : List Bool) :
    let p := Track.Fixed.source
    let x := initial (p:=p) r b w
    let y := CTS.next (p:=p) ⟨r,b::w⟩
    let z := CTS.next y
    let G := range p w.length
    let B := base p w.length
    (∃k,trigger x B G 16 k) ∧ ∀k,trigger x B G 16 k →
      (k<32 ↔ CTS.halted y) ∧
      (halt x p B G k=true ↔ CTS.halted z) ∧
      ∀c v,y.tape=c::v →
        k/32=number v ∧ lengthAt p w.length (k%32)=v.length ∧
        phase p k=z.phase.val ∧
        (∀a≤number z.tape,word x p B G k a=(a != number z.tape)) := by
  have h := stepsTwo (p:=Track.Fixed.source) r b w
  refine ⟨⟨_,h.1⟩,fun k l => ?_⟩
  have a := h.2 k l
  refine ⟨a.first,a.second,?_⟩
  intro c v e
  obtain ⟨q,u,_,i,j⟩ := a.suffix c v e
  exact ⟨q,u,i,j⟩

end Return

end Tag

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
