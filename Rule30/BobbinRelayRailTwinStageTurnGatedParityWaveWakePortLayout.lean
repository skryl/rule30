import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortIndex

/-!
A receiver template and phase chosen before the arithmetic inputs.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def warm (x : Row) (o : Int) (T n N r : Nat) :=
  release N+r+4*since x o T (n+1)

def visit (x : Row) (o : Int) (T n N r : Nat) (w : Tape) :=
  let t := warm x o T n N r
  t+4*index x o T t w n

def edge (x : Row) (o : Int) (T n : Nat) := address x o T n-1

def layout (x : Row) (o : Int) (T n N r : Nat) (w : Tape) (i j : Nat) (c : Bool) :=
  matchAt x o (visit x o T n N r w) (edge x o T n) N i j c r

variable {x : Row} {o : Int} {T n N r : Nat}

theorem current (x : Row) (o : Int) (T n N r : Nat) (w : Tape) :
    since x o T (n+1)≤visit x o T n N r w ∧
    (visit x o T n N r w)%4=(date N r)%4 := by
  unfold visit warm
  try dsimp only
  have a := residue N r (since x o T (n+1))
  omega

theorem word (h : Drifted x o T) (n N r : Nat) (w : Tape) :
    ∀k<n,read x o T (visit x o T n N r w) k=w k := by
  apply initialized h
  have e := Wire.since_le (x:=x) (o:=o) (T:=T) (n:=n+1) (Nat.le_succ n)
  unfold warm
  omega

theorem edge_eq (h : Drifted x o T) (n : Nat) :
    edge x o T n+1=address x o T n := by
  have g := deep h n
  unfold edge
  omega

theorem bandTime (x : Row) (o : Int) (T n : Nat) : T≤since x o T n := by
  exact Wire.since_le (x:=x) (o:=o) (T:=T) (Nat.zero_le n)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port
