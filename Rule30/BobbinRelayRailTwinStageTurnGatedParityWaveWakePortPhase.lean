import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePort

/-!
A fixed initial phase shift keeps the absolute periodic background unchanged.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- Choose a frame phase with at most three initial Rule 30 ticks.
This number depends on the receiver format, never on the debit. -/
def skip (r : Nat) := (4-r%4)%4

def date (N r : Nat) := release N-skip r

def align (x : Row) (D r : Nat) : Row :=
  fun z => Rule30.run x (skip r) (z-↑D-↑(skip r))

def load (N i j : Nat) (c : Bool) (D r : Nat) (y : Tape) :=
  align (seed N i j c y) D r

theorem length (N r : Nat) : skip r+date N r=release N := by
  unfold date release Bank.start skip
  omega

theorem residue (N r u : Nat) :
    (release N+r+4*u)%4=(date N r)%4 := by
  have h := length N r
  unfold skip at h
  omega

theorem flow (x : Row) (D r t : Nat) (z : Int) :
    Rule30.run (align x D r) t z=
      Rule30.run x (skip r+t) (z-↑D-↑(skip r)) := by
  induction t generalizing z with
  | zero => rfl
  | succ t ih =>
    change Rule30.step (Rule30.run (align x D r) t) z =
      Rule30.step (Rule30.run x (skip r+t)) (z-↑D-↑(skip r))
    unfold Rule30.step
    rw [ih,ih,ih,
      show z-1-↑D-↑(skip r)=z-↑D-↑(skip r)-1 by omega,
      show z+1-↑D-↑(skip r)=z-↑D-↑(skip r)+1 by omega]

theorem through (x : Row) (o : Int) (D r t : Nat) (d : Int) :
    rail (align x D r) o t d=rail x o (skip r+t) (d-↑D) := by
  unfold rail
  rw [flow]
  exact congrArg (Rule30.run x (skip r+t)) (by omega)

theorem translated (x : Row) (o : Int) (D r : Nat) (d : Int)
    {t u : Nat} (e : skip r+t=u) :
    rail (align x D r) o t d=rail x o u (d-↑D) := by
  exact (through x o D r t d).trans
    (congrArg (fun k => rail x o k (d-↑D)) e)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port
