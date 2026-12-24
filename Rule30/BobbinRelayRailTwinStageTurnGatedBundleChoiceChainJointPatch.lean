import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainJointOrbit

/-!
Direct loading of both registers with a linear-size finite patch.
The same compact encoder accepts more general western programs.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Joint

variable {f : Tape → Tape} {n B i j : Nat}

def width (i j : Nat) := (i+j+11)/22
def phase (i j : Nat) := 22*width i j+10-j
def bias (i j : Nat) := 154*width i j+634-i-j
def length (i j : Nat) := Reread.depthAt (width i j) 0
def build (i j : Nat) := Reread.tape false false (width i j) 0 (phase i j)
def start (u : Flow.Program) (i j : Nat) := Flow.row (build i j) (length i j) (bias i j) j u

theorem size (i j : Nat) : i+j≤22*width i j+10 := by unfold width;omega

theorem load (i j : Nat) : Supports (build i j) (length i j) (bias i j) i j := by
  intro s
  have h := size i j
  have a : Turn.back false (width i j) 0=22*width i j+10 := by
    simp [Turn.back,Stage.rate]
  have b : phase i j≤Turn.back false (width i j) 0 := by rw [a,phase];omega
  have t := Reread.prepared false false (width i j) 0 (phase i j) b s
  have f : Turn.front false (width i j) 0+phase i j+(3*Turn.speed false+90)=bias i j+i := by
    simp [Turn.front,Turn.speed,phase,bias]
    omega
  rw [f,a,show 22*width i j+10-phase i j=j by unfold phase;omega] at t
  exact t

theorem east (u : Flow.Program) (i j : Nat) (z : Int)
    (l : ↑(12186+2932*width i j : Nat)<z) : start u i j z=false := by
  rw [start,Flow.row,Double.config,RingScan.blank _ _ (by
    unfold length Reread.depthAt Turn.last Stage.ray;omega)]

theorem west (u : Flow.Program) (i j z : Nat) :
    start u i j (407-↑z)=Flow.film u j z := by
  rw [start,Flow.row,Double.config,RingScan.row,if_neg (by omega),
    Flow.ready,Flow.page,Rec.concat,if_neg (by omega)]
  apply congrArg (Flow.film u j)
  omega

def dataWord (i j : Nat) :=
  steps (Reread.source false false (width i j) 0) (15*(132*width i j+534-i))

theorem wordAt (u : Flow.Program) (i j q : Nat) (l : q<length i j) :
    start u i j (↑(length i j+407 : Nat)-↑q)=dataWord i j q := by
  let r := phase i j+90
  have h : ∀t<length i j+130,build i j (Chain.seed (u 0+1)) t=
      RingScan.passes (Reread.source false false (width i j) 0) (15*r+28) t := fun _ v => if_pos v
  have e : 28+15*bias i j=(15*r+28)+15*(132*width i j+534-i) := by
    have := size i j
    unfold r bias phase;omega
  rw [start,Flow.row,Double.config,RingScan.row,if_neg (by omega),
    show (-(↑(length i j+407 : Nat)-↑q-↑(length i j+407 : Nat)) : Int).toNat=q by omega,
    Flow.ready,Flow.page,Rec.concat,if_pos l,Flow.head,through h _ _ (by omega),e,steps_add,cancel]
  rfl

theorem patch (i j : Nat) :
    (∀z≤407-21796*(j:Int), start idle i j z=Orbit.background z) ∧
    (∀z>↑(12186+2932*width i j : Nat),start idle i j z=false) := by
  refine ⟨?_,east _ _ _⟩
  rw [start,launch]
  exact Orbit.west _ _ _ _

theorem linear (i j r : Nat) :
    let t := 292+15*i+14850*r
    let z : Int := 292+15*(i:Int)-6946*(r:Int)
    Rule30.run (start idle i j) t z=decide (r<j) ∧
    Rule30.run (start idle i j) (t+1) z=(r==j) := by
  rw [start,launch]
  exact track (load i j) r

end Joint

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
