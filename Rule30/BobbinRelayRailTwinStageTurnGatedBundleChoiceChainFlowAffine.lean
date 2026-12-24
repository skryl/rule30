import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowDigits

/-! Reading the same clock with a fixed multiplier and a bounded correction after the observed digit. All next origins are computed from the report alone. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
open RingScan Carry Shadow.Control Counter Growth Orbit Divide
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

def rounds (d r z a b : Nat) := (a+1)*(r+z)+(d+1)*(b+1)
def paid (r z a : Nat) := r+1+(if z=0 then 0 else a)

def waitFor (d r z a b : Nat) :=
  elapsed (constant d) (rounds d r z a b)+15*paid r z a

def shiftBy (d r z a b : Nat) := distance (constant d) (rounds d r z a b)

variable {d i r z : Nat} {y : Row}

theorem rightTurns (h : 0<d) (i a b : Nat) :
    let s := rounds d (hit d i) (complement d i) a b
    let k := (a+1)*ceiling d i+(b+1)
    state (constant d) 0 s=0 ∧ earned (constant d) 0 s=k := by
  dsimp only [rounds]
  rw [boundary h i,Nat.mul_left_comm (a+1),←Nat.mul_add]
  exact whole d _

theorem paidBalance (h : 0<d) (i a b : Nat) :
    paid (hit d i) (complement d i) a+(a*(i/d)+b)=i+((a+1)*ceiling d i+(b+1)) := by
  have e : complement d i=0 ↔ i%d=0 := by rw [←(phaseAt h i).1,exactHit h i]
  simp only [paid,hit,ceiling,e,Nat.succ_mul]
  split <;> simp only [Nat.mul_add,Nat.mul_zero,Nat.mul_one] <;> omega

theorem affine (h : 0<d) (v : admits y d i) (e : report y d r z) (a b : Nat) :
    admits (view y (waitFor d r z a b) (shiftBy d r z a b)) d (a*(i/d)+b) := by
  obtain ⟨rfl,rfl⟩ := agrees (admitReport h v) e
  obtain ⟨f,n,B,p,rfl⟩ := v
  let s := rounds d (hit d i) (complement d i) a b
  obtain ⟨g,C,w,v⟩ := walk p (constant d) s
  obtain ⟨reset,count⟩ := rightTurns h i a b
  have k : state (constant d) 0 s=0 := reset
  rw [k] at w v
  have l : paid (hit d i) (complement d i) a+(a*(i/d)+b)=i+earned (constant d) 0 s := by
    rw [count]
    exact paidBalance h i a b
  refine ⟨_,_,_,spending w l,?_⟩
  rw [row,later,waitFor,steps_add,v,delay w l]
  rfl

theorem ordinary (d r z : Nat) :
    waitFor d r z 1 0=restart d r z ∧ shiftBy d r z 1 0=displacement d r z := by
  simp [waitFor,shiftBy,rounds,paid,restart,displacement,returnAt,extra]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
