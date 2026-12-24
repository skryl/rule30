import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainTagReturnResult

/-!
Compact one-rule launch for independent direct replay. For each fixed
program, the two one-bit inputs use the same prefix parameters. Only
the branch bit in the initial generator differs.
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

variable {p : CTS.Program}

def single (p : CTS.Program) (b : Bool) :=
  Reread.tape false (!b) 1 0 (30-4*range p 0)

def smallRow (p : CTS.Program) (b : Bool) :=
  let G := range p 0
  original (bank p (single p b) (Reread.depthAt 1 0) G 0)
    (edge p (Reread.depthAt 1 0) G 0) (program p 0)

theorem prepare (u : p.size=1) (g : range p 0≤7) (r : Fin p.size) (b : Bool) :
    let G := range p 0
    Supports (single p b) (Reread.depthAt 1 0) (786-4*G) 0
      (seedAt (p:=p) G r b []) := by
  dsimp only
  intro s
  have v : r.val=0 := by omega
  have a : 30-4*range p 0≤Turn.back (!b) 1 0 := by
    cases b <;> simp [Turn.back,Stage.rate] <;> omega
  have h := Reread.prepared false (!b) 1 0 (30-4*range p 0) a s
  have e : Turn.front false 1 0 + (30-4*range p 0)+(3*Turn.speed false+90)=
      786-4*range p 0+0 := by
    simp [Turn.front,Turn.speed];omega
  have k : Turn.back (!b) 1 0-(30-4*range p 0)=seedAt (p:=p) (range p 0) r b [] := by
    cases b <;> simp [seedAt,Divide.encode,bound,raw,radix,scale,degree,number,digit,
      Turn.back,Stage.rate,u,v] <;> omega
  rw [e,k] at h
  exact h

theorem compact (u : p.size=1) (g : range p 0≤7) (r : Fin p.size) (b : Bool) :
    let G := range p 0
    let B := bias p (786-4*G) G 0
    let x := smallRow p b
    let y := CTS.next (p:=p) ⟨r,[b]⟩
    trigger x B G (radix p) (address (p:=p) r b []) ∧
    ∀k,trigger x B G (radix p) k → Complete x B G 0 k y :=
  result (p:=p) r b [] (delivered (p:=p) (range p 0) r b [] (prepare u g r b))

end Return

end Tag

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
