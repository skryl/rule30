import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowFrame
import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowSync

/-! A new admission for the quotient, including a zero rear, on the same unedited Rule 30 orbit. The reported times select a view. Nothing is written at that time. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
open RingScan Carry Shadow.Control Counter Growth Orbit Divide
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

def admits (y : Row) (d i : Nat) : Prop :=
  ∃f n B, Supports f n B i 0 ∧ y=row f n B 0 (constant d)

def restart (d r z : Nat) :=
  elapsed (constant d) (returnAt d r z)+15*extra r z

def displacement (d r z : Nat) := distance (constant d) (returnAt d r z)

def port (y : Row) (d r z : Nat) := view y (restart d r z) (displacement d r z)

variable {d i r z : Nat} {y : Row}

theorem starts (d i : Nat) : admits (machine d i) d i := ⟨_,_,_,load i,rfl⟩

theorem admitReport (h : 0<d) (v : admits y d i) : report y d (hit d i) (complement d i) := by
  obtain ⟨f,n,B,p,rfl⟩ := v
  refine ⟨firstAt p h,?_,?_⟩
  · intro k a
    exact (lagRead p h (Nat.le_of_lt a)).trans (beq_eq_false_iff_ne.mpr (Nat.ne_of_lt a))
  exact (lagRead p h (Nat.le_refl _)).trans (beq_self_eq_true _)

theorem again (h : 0<d) (v : admits y d i) (e : report y d r z) :
    admits (port y d r z) d (i/d) := by
  obtain ⟨rfl,rfl⟩ := agrees (admitReport h v) e
  obtain ⟨f,n,B,p,rfl⟩ := v
  let r := hit d i
  let z := complement d i
  let a := returnAt d r z
  obtain ⟨g,C,w,v⟩ := walk p (constant d) a
  obtain ⟨reset,carry⟩ := synchronized h i
  have b : state (constant d) 0 a=0 := reset
  rw [b] at w v
  have l : extra r z+i/d=i+earned (constant d) 0 a := carry
  refine ⟨_,_,_,spending w l,?_⟩
  rw [port,row,later,restart,steps_add,v,delay w l]
  rfl

theorem visible (v : admits y d i) :
    ∀k≤i, Rule30.run y (15*k) (↑(15*k : Nat)+408)=(k != i) := by
  obtain ⟨f,n,B,p,rfl⟩ := v
  intro k g
  have u := (screen p (constant d) 0).1 k g
  simpa only [front,elapsed,distance,earned,Nat.zero_add,Nat.add_zero,Int.ofNat_zero,
    Int.sub_zero] using u

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
