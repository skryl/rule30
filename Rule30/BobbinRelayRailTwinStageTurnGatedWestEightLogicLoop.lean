import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLogicGate

/-!
The fixed cycle 3,4,6 on one unmodified orbit. Every third operation
is a multiplexer on the feedback pin and two physical cells of the
growing register. The very same output is the contact at the start
of the next three-command cycle.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 9600
set_option maxHeartbeats 5200000

def code (i : Fin 3) := if i=0 then three else if i=1 then four else six
def data (w t : Nat) := compute (Loop.trace (Loop.ring code) 0 t) w

theorem step (w t : Nat) :
    data w (t+1)=transfer (code (Loop.position t)) (data w t) := by
  rw [data,Loop.trace,Loop.compute_end,Loop.address]
  rfl

theorem startCycle (k : Nat) : code (Loop.position (3*k))=three := by
  rw [show Loop.position (n:=2) (3*k)=0 by apply Fin.ext;change (3*k)%3=0;omega]
  rfl

theorem middleCycle (k : Nat) : code (Loop.position (3*k+1))=four := by
  rw [show Loop.position (n:=2) (3*k+1)=1 by apply Fin.ext;change (3*k+1)%3=1;omega]
  rfl

theorem endCycle (k : Nat) : code (Loop.position (3*k+2))=six := by
  rw [show Loop.position (n:=2) (3*k+2)=2 by apply Fin.ext;change (3*k+2)%3=2;omega]
  rfl

theorem before (w k : Nat) : data w (3*k+2)=prepare (data w (3*k)) := by
  rw [show 3*k+2=3*k+1+1 from rfl,step,middleCycle,step,startCycle]
  rfl

theorem field (w t i : Nat) : Rule30.run (Loop.row code w) (8*t) (0-↑t+↑i)=
    (data w t).testBit i :=
  (Loop.schedule code w t).2.1 i

/-- There is one fixed cycle. No next command, operand or branch
is supplied to the running orbit at this or any other visit. -/
theorem multiplexer (w k : Nat) :
    let x := Loop.row code w
    let t := 24*k+16
    let p : Int := -3*↑k-2
    Rule30.run x (t+8) (p-1)=
      if Rule30.run x t (p+6) then Rule30.run x t (p+4) else !Rule30.run x t p := by
  have u := (Loop.schedule code w (3*k+2)).2.2
  change _=call _ (data w (3*k+2)%256) at u
  rw [endCycle,before,select,←before,read,←field,←field,←field] at u
  dsimp only
  rw [show 24*k+16=8*(3*k+2) by omega,
    show 8*(3*k+2)+8=8*(3*k+2+1) by omega,
    show (-3*↑k-2:Int)=0-↑(3*k+2:Nat) by omega,
    show (0:Int)-↑(3*k+2:Nat)-1=0-↑(3*k+2+1:Nat) by omega]
  exact u

theorem cycle (w k : Nat) :
    data w (3*(k+1))=transfer six (prepare (data w (3*k))) := by
  rw [show 3*(k+1)=3*k+2+1 by omega,step,endCycle,before]

theorem retained (u v t : Nat)
    (e : ∀i : Nat,Rule30.run (Loop.row code u) (8*t) (0-↑t+↑i)=
      Rule30.run (Loop.row code v) (8*t) (0-↑t+↑i)) : u=v :=
  (Loop.recover (Loop.ring code) 0 (Loop.ring code) 0 u v t e).2

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic
