import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveTrack

/-!
A finite list of literal gates followed by the circulating period-four background.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- A literal OR input and an output polarity. -/
structure Cmd where
  a : Bool
  b : Bool
  deriving DecidableEq

def Cmd.play (w : Cmd) (r : Bool) := w.b ^^ (w.a || r)

def fold (r : Bool) : List Cmd → Bool
  | [] => r
  | w::ws => fold (w.play r) ws

def put (w : Cmd) (y : Tape) : Tape
  | 0 => w.a
  | 1 => w.b
  | i+2 => send (Growth.triple w.a w.b) y i

theorem loaded (w : Cmd) (y : Tape) : drift (put w y)=y := by
  let c := Growth.triple w.a w.b
  refine Eq.trans ?_ (Repeat.fillSend c y)
  funext i
  match i with
  | 0 =>
    have g : c.opened=(w.b || w.a) := by
      unfold c Growth.triple
      cases w.b <;> cases w.a <;> decide
    rw [drift,fill,g]
    rfl
  | 1 =>
    have g : c.bit=w.b := by
      unfold c Growth.triple
      cases w.b <;> cases w.a <;> decide
    rw [drift,fill,g]
    rfl
  | i+2 => rfl

/-- The suffix is obtained from the public start date and the literal
instructions only. It does not depend on either count or the guard. -/
def panel (t : Nat) : List Cmd → Tape
  | [] => band t
  | w::ws => put w (panel (t+1) ws)

theorem next (t : Nat) (w : Cmd) (ws : List Cmd) :
    drift (panel t (w::ws))=panel (t+1) ws := loaded _ _

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave
