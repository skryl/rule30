import Rule30.BobbinLogicTailBoundaryFourSignal
import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairDfaRun

/-! A live command requires only one of four physical table records.
The raw zero flag controls the pending low insertion, and the table
update consumes neither the flag nor the nine-stage control. This is
a conditional connection. A physical supplier of the command records
and a FIFO rear under the raw gate are still missing. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Boundary.Four
open Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair
open Relay.Shadow.Control (drop)
open RingScan (steps steps_add)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 2000000

structure Pins where
  pos : Digit
  pc : PC
  data : Word

def pins (x : Cell) : Pins := ⟨x.1.pos,x.1.pc,x.2⟩
def key : Pins → Dfa.Map
  | ⟨_,_,[]⟩ => id
  | ⟨p,_,b::_⟩ => table p b

def rear (z : Bool) : Pins → Pins
  | ⟨p,i,[]⟩ => ⟨p,i,[]⟩
  | ⟨p,i,b::w⟩ =>
    let high := if b then (if z then pad i else [])++birth p else []
    ⟨p+1,if b && z then i+1 else i,w++high⟩

def report (v : Pins) (z : Bool) :=
  decide (v.data.head?=some true ∧ z=true ∧ v.pc=1 ∧ v.pos≠1)

theorem update (v : Cell) :
    key (pins v) v.1.mode=(next v).1.mode ∧
    rear (decide (v.1.mode.val=0)) (pins v)=pins (next v) ∧
    report (pins v) (decide (v.1.mode.val=0))=read v := by
  obtain ⟨⟨p,d,i⟩,_|⟨b,w⟩⟩ := v
  · exact ⟨rfl,rfl,by simp [report,pins,read]⟩
  have g : d.val=0 ↔ d=0 := ⟨fun h => Fin.ext h,fun h => by rw [h];rfl⟩
  simp [key,pins,next,tick,rear,emit,report,read,flag,g]

/-- The four choices depend on just the high bit and phase-four flag. -/
theorem four (p : Digit) (b : Bool) :
    table p b=table (if p=4 then 4 else 0) b := by
  funext s
  by_cases g : p=4 <;> simp [table,g]

def Mounted (x : RingScan.Tape) (n : Nat) (v : Cell) :=
  Meter.State x n v.1.mode.val (false,false)

theorem port {x s : RingScan.Tape} {n : Nat} {v : Cell}
    (hn : 2≤n) (h : Mounted x n v) (d : drop x n=Dfa.load (key (pins v)) s) :
    Mounted (steps x 1002) (n+1503) (next v) ∧ drop (steps x 1002) (n+1503)=s ∧
    rear (Meter.probe x n) (pins v)=pins (next v) ∧
    report (pins v) (Meter.probe x n)=read v := by
  obtain ⟨a,b,c⟩ := Dfa.step (i:=v.1.mode) _ hn h d
  obtain ⟨g,j,k⟩ := update v
  rw [g] at b
  rw [a]
  exact ⟨b,c,j,k⟩

def raw (x : RingScan.Tape) (n j : Nat) := steps x (1002*j+15) (n+1503*j+10)

structure Supply (x : RingScan.Tape) (n : Nat) (v : Nat → Pins) (m t : Nat) : Prop where
  room : 2≤n
  start : Meter.State x n 0 (false,false)
  queue : v 0=pins (enter (init m))
  stock : ∀j,j≤t → ∃s,drop (steps x (1002*j)) (n+1503*j)=Dfa.load (key (v j)) s
  gate : ∀j,j<t → v (j+1)=rear (raw x n j) (v j)

variable {x : RingScan.Tape} {n m t : Nat} {v : Nat → Pins}

theorem Supply.correct (h : Supply x n v m t) (j : Nat) (l : j≤t) :
    let a := run (enter (init m)) j
    v j=pins a ∧ Mounted (steps x (1002*j)) (n+1503*j) a ∧
    report (v j) (raw x n j)=read a := by
  have e (k : Nat) (o : k≤t) :
      v k=pins (run (enter (init m)) k) ∧
      Mounted (steps x (1002*k)) (n+1503*k) (run (enter (init m)) k) := by
    induction k with
    | zero => exact ⟨h.queue,h.start⟩
    | succ k ih =>
      obtain ⟨a,b⟩ := ih (by omega)
      obtain ⟨s,d⟩ := h.stock k (by omega)
      rw [a] at d
      obtain ⟨g,_,f,_⟩ := port (by have := h.room;omega) b d
      rw [h.gate k (by omega),a,run.add,raw,steps_add,Nat.mul_succ,Nat.mul_succ,
        steps_add,←Nat.add_assoc]
      exact ⟨f,g⟩
  obtain ⟨a,b⟩ := e j l
  obtain ⟨s,d⟩ := h.stock j l
  rw [a] at d
  have f := (port (by have := h.room;omega) b d).2.2.2
  refine ⟨a,b,?_⟩
  rw [a,raw,steps_add]
  exact f

theorem wire {k : Nat} (r : m%5≠0)
    (h : Supply x n v (5^k*m) (instant (init (5^k*m)) k)) :
    let t := instant (init (5^k*m)) k
    (∀j,j<t → report (v j) (raw x n j)=false) ∧
    report (v t) (raw x n t)=true ∧ (v t).pos=1+phase m := by
  obtain ⟨a,b,c⟩ := firstHit k m r
  obtain ⟨e,_,g⟩ := h.correct _ (Nat.le_refl _)
  exact ⟨fun j l => (h.correct j (Nat.le_of_lt l)).2.2.trans (a j l),g.trans b,
    (congrArg Pins.pos e).trans c⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Boundary.Four
