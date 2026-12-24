import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainDriver

/-!
An independently loaded lower register with one live debit argument.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- A sufficient delay between contact and the two-operand gate.
It can be increased at will. -/
def pause (N n d : Nat) := release N+period n+d/2+2

def runAt (x : Row) (o : Int) (T n N r u : Nat) (c : Bool)
    (w : Tape) (b : Bool) (f : Plan) (m : Nat) :=
  driver (input x o T n N r w b c) (input x o T n N r w false c)
    (origin N) (address x o T n) (date N r+u) f m

variable {x : Row} {o : Int} {T n N r u : Nat}

theorem separation (l : pause N n (address x o T n)≤u) (r : Nat) :
    intercept (origin N) (address x o T n) (date N r+u)+2*↑(date N r)≤ -908 ∧
      (↑(address x o T n) : Int)≤2*↑u ∧ period n+1≤u := by
  unfold pause at l
  unfold intercept origin
  omega

theorem share (h : Drifted x o T) (a : 1≤N) (l : pause N n (address x o T n)≤u)
    (r : Nat) (c : Bool) (w : Tape) (b b' : Bool) :
    Shared (input x o T n N r w b c) (input x o T n N r w b' c)
      (origin N) (address x o T n) (date N r)
      (intercept (origin N) (address x o T n) (date N r+u)) := by
  have y := loaded h a (fits b a) (cost b) n r w c
  have z := loaded h a (fits b' a) (cost b') n r w c
  refine ⟨fun j g => (y.2.1.1 _ g).trans (z.2.1.1 _ g).symm,?_⟩
  intro q e
  have d := (separation l r).1
  exact sameWest N 1 (rear b) 1 (rear b') c c (Port.edge x o T n) r _ q (by omega)

theorem stage (h : Drifted x o T) (a : 1≤N) (l : pause N n (address x o T n)≤u)
    (r : Nat) (c : Bool) (w : Tape) (b : Bool) (f : Plan) (m : Nat) :
    Works (runAt x o T n N r u c w b f m) (input x o T n N r w b c)
      (origin N) (address x o T n) (date N r+u) f m := by
  have y := loaded h a (fits b a) (cost b) n r w c
  have q := free h (current x o T n N r w).1 y.2.1
  have d := (separation l r).2.2
  exact copied (share h a l r c w b false) (Nat.le_add_right _ _)
    (Write.Face.high q (by omega)) f m

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain
