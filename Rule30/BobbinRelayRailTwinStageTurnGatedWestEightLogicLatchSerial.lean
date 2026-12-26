import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLogicLatchChain

/-!
A reusable interface to the autonomous cycle beginning with the load
pair 36. All coordinates below refer to the same unmodified launch.
Predictions for a bounded number of sampled gates use only their
light cone. The transfer and write laws have no horizon.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic.Trio.Latch.Serial
open Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 1800000

/-- The three physical inputs to a gate. -/
def ports (w k : Nat) :=
  let t := 16+(128*k+48)
  let p : Int := -8-16*↑k
  (Rule30.run (pre w) t p,Rule30.run (pre w) t (p+8),Rule30.run (pre w) t (p+11))

def mark (w k : Nat) := Rule30.run (pre w) (16+128*k) (1-16*↑k)
def written (w k : Nat) := Rule30.run (pre w) (16+128*k+64) (-5-16*↑k)
def operand (w k : Nat) := (ports w k).2.1 || (ports w k).2.2

variable {w : Nat} {x : Bool}

theorem update (h : (state x).Holds (round w)) (k : Nat) :
    (ports w k).1=mark w k ∧
    written w k=(!mark w k && operand w k) ∧ mark w (k+1)=written w k := by
  have g := forever h k
  dsimp only at g
  dsimp only [ports,mark,written,operand]
  rw [show 16+128*k+48=16+(128*k+48) by omega,
    show 16+128*k+128=16+128*(k+1) by omega,
    show (1:Int)-16*↑k-9= -8-16*↑k by omega,
    show (1:Int)-16*↑k-1= -8-16*↑k+8 by omega,
    show (1:Int)-16*↑k+2= -8-16*↑k+11 by omega,
    show (1:Int)-16*↑k-6= -5-16*↑k by omega,
    show (1:Int)-16*↑k-16=1-16*↑(k+1:Nat) by omega] at g
  exact g

theorem next (h : (state x).Holds (round w)) (k : Nat) :
    mark w (k+1)=(!mark w k && operand w k) := by
  have g := update h k
  exact g.2.2.trans g.2.1

theorem loaded {n : Nat} (h : (state x).Holds (round w)) (z : Nat) (l : 31≤n) :
    (state x).Holds (round (join 1 n w z)) := by
  have a : SameLow 31 (join 1 n w z) w := fun i b => fixPrefix n _ _ i (by omega)
  exact sameBand (stepLocal six (stepLocal three a)) h

theorem limited {n : Nat} (w z k : Nat) (l : 68+112*k≤n) :
    ports (join 1 n w z) k=triple (sample (register (round w) k)) := by
  have a : SameLow (12+7*(Loop.trace (Loop.ring code) 0 (16*k+6)).length+7+7)
      (join 1 n w z) w := by
    rw [Loop.length]
    exact fun i b => fixPrefix n _ _ i (by omega)
  have b : SameLow 12 (data (round (join 1 n w z)) (16*k+6))
      (data (round w) (16*k+6)) :=
    Wire.localProgram _ (stepLocal six (stepLocal three a))
  rw [sampled,sampled,boundary,boundary] at b
  exact (signalsAt _ _).trans (by
    unfold triple
    rw [b 0 (by decide),b 8 (by decide),b 11 (by decide)])

theorem installed (w z n : Nat) (i : Int) (hi : 0≤i) :
    pre (join 1 n w z) i=(join 1 n w z).testBit i.toNat := by
  have h := Loop.lands (Loop.ring code) 14 (join 1 n w z) i.toNat
  rw [show (0:Int)+↑i.toNat=i by omega] at h
  exact h

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic.Trio.Latch.Serial
