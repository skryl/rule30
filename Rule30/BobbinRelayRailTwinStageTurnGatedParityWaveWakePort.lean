import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakeNorNetwork

/-!
Couple an arbitrary western receiver to the actual result of the two-count debit.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

open Sweep.Mark.Join

/-- The arithmetic machine followed by an arbitrary western state
at release. The receiver y can be compiled without knowing i, j, c. -/
def seed (N i j : Nat) (c : Bool) (y : Tape) :=
  Gate.fit N i j c (Repeat.unscan (Gate.script (base N)) y)

def pulse (i j : Nat) := (0 != i-Rear.cost j)

variable {N i j : Nat}

theorem begins (u : i≤N) (v : j≤N) (h : Rear.cost j≤i) (c : Bool) (y : Tape) :
    west (seed N i j c y) (origin N) (release N)=y := by
  have e : base N≤pulses N i j := by
    unfold base pulses credit
    cases j <;> simp [Rear.cost] at h ⊢ <;> omega
  have a := Gate.loaded u v c (Repeat.unscan (Gate.script (base N)) y) e
  rw [Repeat.packed] at a
  funext i
  rw [west,rail,origin,show 2*↑(release N)-908-↑(release N)+(-↑i)=site (release N) i by
    unfold site;omega]
  exact congrFun a i

theorem diagnostic (N i j : Nat) (c : Bool) (y : Tape) (t : Nat) :
    Reread.observeAt (seed N i j c y) t=Reread.observeAt (Bank.initial N i j c) t := by
  rw [seed,Gate.fit,Bank.initial,Reread.cell,Reread.cell]
  exact Gate.kept _ _ _ _ _ (by omega)

theorem firing (u : i≤N) (v : j≤N) (h : Rear.cost j≤i) (c : Bool) (y : Tape) :
    rail (seed N i j c y) (origin N) (release N) 1=pulse i j := by
  rw [rail,origin,show 2*(release N : Int)-908-↑(release N)+1=↑(release N)-907 by omega]
  change Reread.observeAt _ _=_
  rw [diagnostic,←carried N i j c []]
  exact front u v h c [] 0 (Nat.zero_le _)

theorem blank (N i j : Nat) (c : Bool) (y : Tape) (t : Nat)
    (z : Int) (l : ↑(depth N i j+407+t : Nat)<z) :
    Rule30.run (seed N i j c y) t z=false := by
  induction t generalizing z with
  | zero =>
    rw [Rule30.run]
    unfold seed Gate.fit Double.config RingScan.row
    exact if_pos (by omega)
  | succ t ih =>
    rw [Rule30.run,Rule30.step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]
    rfl

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port
