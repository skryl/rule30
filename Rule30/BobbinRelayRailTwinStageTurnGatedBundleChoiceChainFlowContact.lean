import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowSensor

/-! Use only the chosen multiplier, the finite digit and one contact to start the next read. This is an external timing construction. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
open RingScan Carry Shadow.Control Counter Growth Orbit Divide
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

namespace Paths

def pad (d z a b : Nat) := stamp d ((a+1)*z+(d+1)*b) (if z=0 then 0 else a)

theorem padOK (d z a b : Nat) : localStep (pad d z a b) := stepOK ..

theorem startsAt (d a : Nat) : marker d a 0=stamp d (d+1) 1 := by
  simp [marker]

theorem endAt (d r z a b : Nat) :
    join (marker d a r) (pad d z a b)=
      (waitFor d r z a b,shiftBy d r z a b) := by
  rw [marker,pad,plus]
  have s : (a+1)*r+(d+1)+((a+1)*z+(d+1)*b)=rounds d r z a b := by
    rw [rounds,Nat.mul_add,Nat.mul_succ (d+1) b];omega
  rw [s,waitFor,shiftBy,(motion _ _).1,(motion _ _).2]
  have k : 15*rate d=cost d := by unfold rate cost;omega
  have w : size d=width d := by unfold size width span;omega
  rw [k,w]
  rfl

def reads (y : Row) (d r z : Nat) :=
  (∀k<r,tap y (gate d k)=true) ∧ tap y (gate d r)=false ∧
  (∀l<z,tap y (lag d r l)=false) ∧ tap y (lag d r z)=true ∧ z<d

def transit (y : Row) (d a b z : Nat) (p : Point) :=
  ∃r m n, reads y d r z ∧ marker d a m=follower d r n ∧
    p=join (marker d a m) (pad d z a b)

variable {y : Row} {d i a b r z : Nat} {p : Point}

theorem byCells : reads y d r z ↔ report y d r z ∧ z<d := by
  simp only [reads,gateRead,lagRead,report,first,and_assoc]

theorem fullReading (h : 0<d) (g : admits y d i) :
    reads y d r z ↔ r=hit d i ∧ z=complement d i := by
  rw [byCells]
  constructor
  · intro l;exact agrees l.1 (admitReport h g)
  rintro ⟨rfl,rfl⟩
  exact ⟨admitReport h g,(phaseAt h i).2⟩

theorem visits (h : 0<d) (g : admits y d i) :
    transit y d a b z p ↔ z=complement d i ∧
    p=(waitFor d (hit d i) z a b,shiftBy d (hit d i) z a b) := by
  constructor
  · rintro ⟨r,m,n,l,e,u⟩
    obtain ⟨rfl,rfl⟩ := contact.mp e
    obtain ⟨k,v⟩ := (fullReading h g).mp l
    exact ⟨v,by rw [u,k,endAt]⟩
  rintro ⟨v,e⟩
  let m := hit d i
  exact ⟨m,m,a*m,(fullReading h g).mpr ⟨rfl,v⟩,contact.mpr ⟨rfl,rfl⟩,e.trans (endAt ..).symm⟩

theorem effect (h : 0<d) (g : admits y d i) (e : transit y d a b z p) :
    z<d ∧ residual d z=i%d ∧ 0<p.1 ∧ admits (view y p.1 p.2) d (a*(i/d)+b) := by
  obtain ⟨rfl,rfl⟩ := (visits h g).mp e
  have u := (division h i).2 _ _ (produced h i)
  exact ⟨u.1,u.2.2,by dsimp only [waitFor,paid];omega,affine h g (admitReport h g) a b⟩

end Paths

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
