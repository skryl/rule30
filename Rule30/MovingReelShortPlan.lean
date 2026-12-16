import Rule30.MovingReelShortScan

/-! Command sequences for the release, approach and return. -/
namespace Rule30.MovingReel
namespace Retry
namespace Short
open ForwardLoom.Braid.Bell110Dock.Cert
open ForwardLoom.Braid.Bell110Dock.Cert renaming control → programRow
open Routing (Op)
open Routing.Op (LeftEq readied)
open Packet (Has agree evolve)
open CyclicScan HiddenTile HiddenTile.Holly.Home
open Two.Feedback.Control

def dense := (Shuttle.Dual.device (MovingReel.table Retry.table)).tape
def collectOps := device false :: promote :: dense.map Dense.cmd
def readyOps := [Retry.send, Retry.gate]
def initOps := [Mint.start.op, skirt] ++ readyOps
def travelOps := List.replicate 102 (railPort true) ++ readyOps
def returnOps := asOps (Nine.landing false) ++ [settle] ++ readyOps
def releaseOps := [Shuttle.Dual.rise] ++ keys spins ++ asOps Nine.send ++ [spacer]

theorem denseSafe : Safe (dense.map Dense.cmd) := by
  intro o h
  obtain ⟨a,l,rfl⟩ := List.mem_map.mp h
  exact Dense.shielded (List.all_eq_true.mp
    (Shuttle.Dual.device (MovingReel.table Retry.table)).safe a l)

theorem collectSafe : Safe collectOps := by
  intro o h
  simp only [collectOps,List.mem_cons] at h
  rcases h with rfl|rfl|l
  · exact device.safe false
  · exact promote.safe
  exact denseSafe o l

theorem readySafe : Safe readyOps := by
  intro o h
  simp only [readyOps,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact Retry.sendSafe
  exact Retry.gateSafe

theorem initSafe : Safe initOps := by
  apply Safe.add _ readySafe
  intro o h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact Mint.safe _
  exact skirt.safe

theorem travelSafe : Safe travelOps := by
  apply Safe.add _ readySafe
  intro o h
  rw [(List.mem_replicate.mp h).2]
  exact railPort.safe _

theorem returnSafe : Safe returnOps := by
  exact ((batchSafe (Nine.landing.safe false)).add
    (show Safe [settle] from by intro o l;rw [List.mem_singleton.mp l];exact settle.safe)).add readySafe

theorem releaseSafe : Safe releaseOps := by
  have l : Safe [Shuttle.Dual.rise] := by
    intro o l;rw [List.mem_singleton.mp l];exact Shuttle.Dual.riseSafe
  have u : Safe [spacer] := by intro o l;rw [List.mem_singleton.mp l];exact spacerSafe
  exact ((l.add (keySafe _)).add (batchSafe Nine.outgoing)).add u

theorem denseOps (p : List Nat) (y : Row) :
    programRow (p.map Dense.cmd) y=Dense.load p y := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    change (Dense.cmd a).load (programRow (p.map Dense.cmd) y)=_
    rw [ih];rfl

theorem collectPlan (y : Row) : programRow collectOps (Shuttle.socket (go y))=unit y := by
  rw [collectOps,programRow,programRow,denseOps];rfl

theorem approach (m : Nat) :
    programRow (List.replicate m (railPort true) ++ readyOps) feeder=line m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [List.replicate_succ,List.cons_append,programRow,ih];rfl

def tail (y : Row) := Holly.batch (Nine.landing false) (settle.load (Retry.load y))
theorem returnPlan (y : Row) : programRow returnOps y=tail y := by
  rw [returnOps,cat,cat,batch];rfl

theorem releasePlan (y : Row) : LeftEq (go y) (programRow releaseOps (Nine.arm 1121 (tail y))) := by
  rw [releaseOps,cat,cat,cat,ForwardLoom.Braid.Bell110Dock.Cert.key,batch]
  apply equalOp Shuttle.Dual.riseSafe
  intro i l
  apply Holly.Home.loadSame spins l
  intro j _ g
  apply batchSame _ Nine.outgoing g
  intro v _ h
  exact padding (Nine.arm 1121 (tail y)) v h

theorem last (y : Row) : Has (Nine.arm 1121 (tail y)) (-85) 85 finish := by
  have h : ∀i : Fin 85,finish.testBit i.val=Nine.low (-85+↑i.val) := by decide +kernel
  intro i l
  rw [Nine.arm,if_neg (by unfold Nine.rail;omega)]
  exact h ⟨i,l⟩

end Short
end Retry
end Rule30.MovingReel
