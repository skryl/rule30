import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakeWireBusAlign

/-!
A two-lane eastbound schedule and the five actual sites of a gate.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Wire.Bus
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

open Write

/-- A rank i joins one of two adjacent rays during a frame. -/
def delay (x : Row) (o : Int) (T i : Nat) := address x o T i/2

def lane (x : Row) (o : Int) (T i : Nat) := address x o T i%2

def front (o : Int) (t k p : Nat) := o-2*(↑t+4*↑k)+↑p-2

def date (x : Row) (o : Int) (T t k i : Nat) := t+delay x o T i+4*k

def incoming (x : Row) (o : Int) (T t k : Nat) : Tape :=
  fun i => Write.line x o T i (t+delay x o T i) k

def operand (x : Row) (o : Int) (T t : Nat) :=
  draw x o T t (delay x o T)

def emitted (x : Row) (o : Int) (T t : Nat) :=
  draw x o T t (fun i => delay x o T i+1)

/-- The guard, new operand and its copy are on the two immediately
adjacent right-moving lines. The control and result occupy the same line. -/
def Pins (x : Row) (a : Int) (s : Nat) (c b y : Bool) :=
  Rule30.run x s (↑s+a)=c ∧
  Rule30.run x s (↑s+a+1)=false ∧
  Rule30.run x s (↑s+a+2)=b ∧
  Rule30.run x (s+1) (↑s+1+a)=y ∧
  Rule30.run x (s+1) (↑s+1+a+2)=(!b) ∧
  y=(c ^^ b)

variable {x : Row} {o : Int} {T t k i : Nat}

theorem location (x : Row) (o : Int) (T t k i : Nat) :
    point o (date x o T t k i) (↑(address x o T i)-2)=
      front o t k (lane x o T i) := by
  unfold point date delay front lane
  omega

theorem result (x : Row) (o : Int) (T t k i : Nat) :
    emitted x o T t k i=
      rail x o (date x o T t k i+1) (address x o T i) := by
  simp only [emitted,draw,read,date]
  rw [show t+(delay x o T i+1)+4*k=t+delay x o T i+4*k+1 by omega]

theorem literal {s : Nat} {d a : Int} {b c y : Bool}
    (q : point o s (d-2)=a) (g : Gate x o d s c b)
    (u : rail x o (s+1) (d+2)=(!b)) (v : y=rail x o (s+1) d) :
    Pins x a s c b y := by
  unfold point at q
  rcases g with ⟨z,w,l,r⟩
  unfold rail at z w l r u v
  refine ⟨?_,?_,?_,?_,?_,v.trans r⟩
  · rwa [show ↑s+a=o-↑s+(d-2) by omega]
  · rwa [show ↑s+a+1=o-↑s+(d-1) by omega]
  · rwa [show ↑s+a+2=o-↑s+d by omega]
  · rw [show ↑s+1+a=o-↑(s+1 : Nat)+d by omega,v]
  rwa [show ↑s+1+a+2=o-↑(s+1 : Nat)+(d+2) by omega]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Wire.Bus
