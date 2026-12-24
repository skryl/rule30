import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightVerify

/-!
Transfer both finite rank checks to every east half-line, including infinite inputs.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {x : Row} {o : Int}

def frame (x : Row) (o : Int) (k : Nat) := word (Rule30.run x (8*k)) (o-↑k) 16

theorem frameRank (x : Row) (o : Int) (k : Nat) :
    useRank (frame x o k)<6 ∧ setRank (frame x o k)<12 := by
  let w := frame x o k
  have h := bounds ⟨w%512,by omega⟩
  have q := projections (u:=w) (v:=w%512) (by omega)
  rw [q.1,q.2]
  exact h

theorem framePins (x : Row) (o : Int) (k : Nat) :
    gate (frame x o k)=gate (inputs x o k) ∧
    gate (frame x o k ^^^ 1)=gate (inputs x o k ^^^ 1) := by
  apply paired
  have g : frame x o k%64=inputs x o k := restrictWord _ _ (m:=6) (n:=16) (by decide)
  have l : inputs x o k<64 := pack_lt _ _
  exact g.trans (Nat.mod_eq_of_lt l).symm

theorem frameNext (h : Wall x o) (k : Nat) :
    useRank (advance (frame x o k))=useRank (frame x o (k+1)) ∧
    setRank (advance (frame x o k))=setRank (frame x o (k+1)) := by
  apply projections
  rw [frame,frame,Nat.mul_succ,Rule30.run_add,show o-↑(k+1 : Nat)=o-↑k-1 by omega,
    nextNine (repeats h k)]
  exact (restrictWord _ _ (m:=9) (n:=16) (by decide)).symm

theorem frameCheck (x : Row) (o : Int) (k : Nat) : certificate (frame x o k)=true := by
  let w := frame x o k
  have a : w<65536 := pack_lt _ _
  exact verified a

theorem descending (h : Wall x o) (k : Nat) :
    (uses (inputs x o k)=false → useRank (frame x o (k+1))<useRank (frame x o k)) ∧
    (sets (inputs x o k)=false → setRank (frame x o (k+1))<setRank (frame x o k)) := by
  have e := frameCheck x o k
  rw [certificate,Bool.and_eq_true,(frameNext h k).1,(frameNext h k).2,uses,sets,
      (framePins x o k).1,(framePins x o k).2] at e
  constructor
  · intro a
    have q := e.1
    rw [←uses,a,Bool.false_or] at q
    exact of_decide_eq_true q
  intro a
  have q := e.2
  rw [←sets,a,Bool.false_or] at q
  exact of_decide_eq_true q

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight
