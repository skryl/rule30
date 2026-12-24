import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowDetector

/-! One effective input compiler for all natural numbers. The finite patch is independent of the divisor. The periodic western program and sampling coordinates are independent of the dividend. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
open RingScan Carry Shadow.Control Counter Growth Orbit Divide
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

def length (i : Nat) := i-500
def bias (i : Nat) := 154*length i+634-i
def input (i : Nat) := Reread.tape false false (length i) 0 (22*length i+10)
def extent (i : Nat) := Reread.depthAt (length i) 0

theorem load (i : Nat) : Supports (input i) (extent i) (bias i) i 0 := by
  intro s
  have a : 22*length i+10=Turn.back false (length i) 0 := by simp [Turn.back,Stage.rate]
  have t := Reread.prepared false false (length i) 0 (22*length i+10) (Nat.le_of_eq a) s
  have e : Turn.front false (length i) 0+(22*length i+10)+(3*Turn.speed false+90)=bias i+i := by
    simp [Turn.front,Turn.speed,bias,length];omega
  rw [e,←a,Nat.sub_self] at t
  exact t

def machine (d i : Nat) := row (input i) (extent i) (bias i) 0 (constant d)

theorem west (d i z : Nat) :
    machine d i (407-↑z)=film (constant d) 0 z := by
  rw [machine,row,Double.config,RingScan.row,if_neg (by omega),ready,page,Rec.concat,
    if_neg (by omega)]
  apply congrArg (film (constant d) 0)
  omega

def dataWord (i : Nat) :=
  steps (Reread.source false false (length i) 0) (15*(132*length i+534-i))

theorem literal (d i q : Nat) (g : q<extent i) :
    machine d i (↑(extent i+407 : Nat)-↑q)=dataWord i q := by
  let r := 22*length i+10+90
  have h : ∀t<extent i+130,input i (seed (constant d 0+1)) t=
      passes (Reread.source false false (length i) 0) (15*r+28) t := fun _ v => if_pos v
  have e : 28+15*bias i=(15*r+28)+15*(132*length i+534-i) := by
    unfold r bias length
    omega
  rw [machine,row,Double.config,RingScan.row,if_neg (by omega),
    show (-(↑(extent i+407 : Nat)-↑q-↑(extent i+407 : Nat)) : Int).toNat=q by omega,
    ready,page,Rec.concat,if_pos g,head,through h _ _ (by omega),e,steps_add,cancel]
  rfl

theorem east (d i : Nat) (z : Int) (g : ↑(12186+2932*length i : Nat)<z) :
    machine d i z=false := by
  rw [machine,row,Double.config,RingScan.blank _ _ (by unfold extent Reread.depthAt last Stage.ray;omega)]

theorem shared {d : Nat} (h : 0<d) (i : Nat) :
    let y := machine d i
    (∀z,y (407-↑(period d+z : Nat))=y (407-↑z)) ∧
    (∀z>↑(12186+2932*length i : Nat),y z=false) ∧
    (∀r,observations y (constant d) r (i+earned (constant d) 0 r) (state (constant d) 0 r)) ∧
    (∀r,first y d r ↔ r=hit d i) ∧
    ((∃r,first y d r ∧ answer y d r=true) ↔ d ∣ i) := by
  have a := firstAt (load i) h
  refine ⟨?_,east d i,screen (load i) _,fun r => ⟨fun t => unique t a,?_⟩,yes (load i) h⟩
  · intro z
    rw [west,west,periodic]
  rintro rfl
  exact a

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
