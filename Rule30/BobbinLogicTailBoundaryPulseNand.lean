import Rule30.BobbinLogicTailBoundaryPulseSelect
import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairArmRun

/-! A raw output becomes the first raw command of the next receiver.
The second operand occupies one live cell 419 ticks after that first
command. At the next command cut the only dependence of the supplied
suffix on either operand is its first cell. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace Field.Pair.BoundaryPulse.Nand
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

variable {x s : Tape} {n : Nat} {a b : Bool}

def socket (a : Bool) (s : Tape) := BoundaryPin.load a (Gate.cycle.load s)
def cap (s : Tape) := Arm.stock (drop (socket false s) 1)
def slot (b : Bool) (s : Tape) := load b (Select.load (cap s))
def mode (a : Bool) : Fin 4 := if a then 0 else 2
def index (a b : Bool) : Fin 5 := if b then (if a then 4 else 3) else if a then 1 else 2
def result (a b : Bool) := !(a && b)

structure Ready (x : Tape) (n : Nat) (a : Bool) (s : Tape) : Prop where
  mark : Mark x n Arm.armed
  stock : drop x n=socket a s

theorem Ready.bit (h : Ready x n a s) : x n=a := by
  have t := congrFun h.stock 0
  rw [socket,BoundaryPin.pin] at t
  exact t

theorem Ready.set (h : Ready x n a s) (hn : 2≤n) (z : Bool) :
    Ready (RingScan.replace x n z) n z s := by
  refine ⟨⟨Race.Guard.agree hn h.mark.future
    (fun _ l => (if_neg (Nat.ne_of_lt l)).symm)⟩,?_⟩
  funext j
  rw [socket,BoundaryPin.pin]
  by_cases l : j=0
  · subst j
    exact if_pos rfl
  have v := congrFun h.stock j
  rw [socket,BoundaryPin.pin,if_neg l] at v
  rw [if_neg l,drop,RingScan.replace,if_neg (by omega : n+j≠n)]
  exact v

theorem write (hn : 2≤n) (f : Mark x n (register a))
    (d : drop x n=cap s) : Ready (steps x 42) (n+60) a s := by
  rw [cap] at d
  obtain ⟨m,q,e⟩ := Arm.drive hn f d
  refine ⟨m,?_⟩
  funext j
  rw [socket,BoundaryPin.pin]
  cases j with
  | zero => exact q
  | succ j =>
    rw [if_neg (by omega)]
    rw [drop,show n+60+(j+1)=n+61+j by omega,show j+1=1+j by omega]
    exact congrFun e j

theorem read (hn : 2≤n) (h : Ready x n a s) :
    steps x 7 (n+6)=(!a) ∧
    Mark (steps x 299) (n+451) (label (entering (mode a))) ∧
    drop (steps x 299) (n+451)=s := by
  have u := h.stock
  rw [socket] at u
  have m := BoundaryPin.sensorCell (i:=0) h.mark u
  rw [BoundaryPin.low,decide_eq_true (by rfl),Bool.and_true] at m
  have z := congrArg Bool.not m
  rw [Bool.not_not] at z
  obtain ⟨r,t⟩ := BoundaryPin.run (p:=BoundaryPin.encode 0) a hn h.mark u
  obtain ⟨f,d⟩ := Gate.run .cycle (by omega) r t
  have e : Gate.cycle.update (BoundaryPin.choose a (BoundaryPin.encode 0))=
      entering (mode a) := by cases a <;> rfl
  rw [e,←steps_add] at f
  rw [←steps_add] at d
  exact ⟨z,f,d⟩

theorem retain (hn : 2≤n) (h : Mark x n (label (entering (mode a))))
    (d : drop x n=load b s) :
    steps x 120 (n+186)=(!b) ∧
    Meter.State (steps x 464) (n+702) (Select.value (index a b)).toNat
      (Select.pair (index a b)) ∧ drop (steps x 464) (n+702)=s := by
  have u := run (i:=mode a) hn h d
  cases a <;> cases b <;> exact u

theorem send (hn : 2≤n) (h : Mark x n (label (entering (mode a))))
    (d : drop x n=slot b s) :
    steps x 120 (n+186)=(!b) ∧ Ready (steps x 764) (n+1148) (result a b) s := by
  rw [slot] at d
  obtain ⟨w,u,v⟩ := retain (a:=a) hn h d
  obtain ⟨y,p⟩ := Select.run (j:=index a b) (by omega) u v
  have z : (!Select.value (index a b))=result a b := by cases a <;> cases b <;> rfl
  rw [z] at y
  have g := write (by omega) y p
  rw [←steps_add,←steps_add] at g
  exact ⟨w,g⟩

theorem step (hn : 2≤n) (h : Ready x n a (slot b s)) :
    x n=a ∧ steps x 7 (n+6)=(!a) ∧ steps x 419 (n+637)=(!b) ∧
    Ready (steps x 1063) (n+1599) (result a b) s := by
  obtain ⟨v,m,d⟩ := read hn h
  obtain ⟨w,g⟩ := send (a:=a) (by omega) m d
  rw [←steps_add] at w g
  exact ⟨h.bit,v,w,g⟩

end Field.Pair.BoundaryPulse.Nand

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
