import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightEntryMeet

/-!
Backward assembly attaches any prescribed western field at the collision. It never uses the eastern operand.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Entry
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- Two known inputs at the right edge determine a full preimage
of the requested west half-row by a sequential inverse. -/
def pre (b c : Bool) (p : Nat → Bool) : Nat → Bool
  | 0 => c
  | 1 => b
  | i+2 => p i ^^ (pre b c p (i+1) || pre b c p i)

def prior (b c : Bool) (p : Nat → Bool) (i : Nat) := pre b c p (i+2)

def backing (u z : Bool) (p : Nat → Bool) : Nat → Nat → Bool
  | 0 => p
  | j+1 => prior (carrier u z (j+1)) (!u) (backing u z p j)

variable {x : Row} {a : Int} {p : Nat → Bool} {b c u v z r : Bool} {n : Nat}

theorem wholePre (h : Edge x a (prior b c p)) (f : x a=b) (g : x (a+1)=c)
    (i : Nat) : x (a+1-↑i)=pre b c p i := by
  cases i with
  | zero => simpa [pre] using g
  | succ i =>
    cases i with
    | zero => simpa [pre] using f
    | succ i =>
      rw [show a+1-↑(i+1+1:Nat)=a-1-↑i by omega]
      exact h i

theorem nextEdge (h : Edge x a (prior b c p)) (f : x a=b) (g : x (a+1)=c) :
    Edge (Rule30.step x) (a+1) p := by
  intro i
  rw [Rule30.step,show a+1-1-↑i-1=a+1-↑(i+2:Nat) by omega,
    show a+1-1-↑i+1=a+1-↑i by omega,
    show a+1-1-↑i=a+1-↑(i+1:Nat) by omega,
    wholePre h f g,wholePre h f g,wholePre h f g,localRule,pre]
  generalize pre b c p i=d
  generalize pre b c p (i+1)=e
  cases p i <;> cases d <;> cases e <;> decide

theorem running (h : Edge x a (backing u z p (8*n))) (g : Gap x a n u v z r)
    (t : Nat) (l : t≤8*n) :
    Edge (Rule30.run x t) (a+↑t) (backing u z p (8*n-t)) := by
  induction t with
  | zero => simpa [Rule30.run] using h
  | succ t ih =>
    have q := ih (by omega)
    have e := approach g t (by omega)
    rw [show 8*n-t=8*n-(t+1)+1 by omega,backing] at q
    have d : carrier u z (8*n-(t+1)+1)=carrier u z t := by
      rw [carrier,carrier,show (8*n-(t+1)+1)%2=t%2 by omega]
    rw [d] at q
    rw [Rule30.run,show a+↑(t+1:Nat)=a+↑t+1 by omega]
    exact nextEdge q e.1 e.2

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Entry
