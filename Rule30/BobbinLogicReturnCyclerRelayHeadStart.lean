import Rule30.BobbinLogicReturnCyclerRelayHeadBudget

/-! An exact phase-one budget for the entire startup of the
regenerating two-mode counter. The result uses only the selected
branch and the number of scheduled passes. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Relay.Choice.Head
open HiddenTile.Ivy.Fifo (line)
open Action (act below)
open Drift (Sends)
open Reel (ticks)
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 1400000

theorem other (b : Bool) (m : Nat) :
    pay (signal b++rest b) (program true (code m))=
    pay (signal b++rest b) (program true (code 0)) := by
  have a : Sends (signal b++rest b) (gap true (fun _ => [])) (signal b++still 31) [] :=
    (emitBoth b (fun c => Drift.convert (laneStart true c) (still 31) [])).thenRun
      (Drift.realizes _ _ _ (by cases b <;> rfl))
  have g := a.join ((beginAt b).thenRun (Sends.empty (still 31)))
  have l : Sends (lane b) [0] (lane b) [0] := by cases b <;> exact ⟨rfl,rfl⟩
  have f := l.thenRun (stays 31 1)
  have z : pay (lane b++still 31) [0]=0 := by
    rw [payThen,l.2,idleZero]
    cases b <;> rfl
  have u := free f.1 z
  have t := splice (right++program false (.last writer)) g.1
    ((Reel.copies f m).1.trans (Reel.copies f 0).1.symm) ((u m).trans (u 0).symm)
  simpa only [code,program,hold,List.append_assoc] using t

theorem last (b : Bool) (m : Nat) :
    pay [1] (target b (code m)).ones=pay [1] (writer b).ones := by
  change pay [1] (ticks 0 m++(writer b).ones)=_
  rw [payJoin,(Reel.copies (show Sends [1] [0] [1] [1] from ⟨rfl,rfl⟩) m).1,
    free (show act [0] [1]=[1] from rfl) rfl m,Nat.zero_add]

def initial (k : Nat) := pay (request k) (layout k 0 (code 0))
def middle (b : Bool) := pay (flow b) (fields true (label b)++program true (code 0))
def finalCost (b : Bool) := pay [1] (writer b).ones
def budget (k : Nat) (b : Bool) := initial k+middle b+finalCost b

theorem startup {k n : Nat} {b : Bool} (h : Hits k n b) (m : Nat) :
    let w := seed k n m
    cost w 0 (stamp w (launch k))=budget k b := by
  let w := seed k n m
  have r : Fifo.read w (stamp w 0)=⟨0,layout k n (code m)⟩ := by
    rw [Fifo.exact,turns]
    exact Energy.install _ _
  have a := ((Relay.run true k n).thenRun (transfer true (n+k))).join (load k true (code m))
  have e : act (layout k n (code m)) (request k)=clock k := a.1
  have f := billed r (show 0::act (layout k n (code m)) (request k)=request k++[4] by
    rw [e,fit])
  rw [(size k).1,Nat.zero_add,first,stamp,cost,Nat.zero_add] at f
  have y : Fifo.read w (stamp w (6*k+6))=⟨4,fields true (n+k)++program true (code m)⟩ := by
    unfold w
    rw [Fifo.exact,seed,tape,Energy.install,computed]
  have z := (empty (b:=b) (n:=n+k) h).join (deliver b true (code m))
  have q : 4::act (fields true (n+k)++program true (code m)) (flow b)=flow b++[1] := by
    rw [z.1,flow,toLast,List.cons_append,List.append_assoc]
    rfl
  have p := billed y q
  rw [show (flow b).length=35 by cases b <;> rfl,f,payJoin _ (fields true (n+k)),
      (empty (b:=b) (n:=n+k) h).1,fieldPay b h,other] at p
  have t := binary h (code m)
  dsimp only at t
  have u : Fifo.read w (stamp w (time k))=⟨1,(target b (code m)).ones⟩ := t
  have s : 1::act (target b (code m)).ones [1] = [1]++[cursor b] := by
    change 1::act (ticks 0 m++(writer b).ones) [1]=_
    rw [Action.append,(Reel.copies (show Sends [1] [0] [1] [1] from ⟨rfl,rfl⟩) m).1]
    change 1::act (Drift.convert [1] [cursor b] [2]) [1]=_
    rw [(Drift.realizes [1] [cursor b] [2] rfl).1]
    rfl
  have l := billed u s
  rw [last,show time k=6*k+6+35 by rfl,p] at l
  have g : (label b)%5=label b := by cases b <;> rfl
  dsimp only
  rw [budget,middle,payJoin,(empty g).1]
  exact l

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Relay.Choice.Head
