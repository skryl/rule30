import Rule30.LampStopCarrier29RearmRun
import Rule30.LampStopCarrier29IndexStrobe

/-! A composable physical count register. Every instruction has a fixed amount of space and a fixed nominal time. -/
namespace Rule30.LampStop.Carrier29.Rearm
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

inductive Op
  | add (b : Bool)
  | read (b : Bool)
  | reset (invert : Bool)
  deriving Repr,DecidableEq

def Op.act : Op → Nat → Nat
  | .add b,k => k+b.toNat
  | .read _,k => k
  | .reset d,k => (value d (decide (0<k))).toNat

def Op.span : Op → Nat
  | .add _ => 715
  | .read _ => 1008
  | .reset d => width d

def Op.ticks : Op → Nat
  | .add _ => 488
  | .read _ => 718
  | .reset d => cost d

def Op.slot : Op → Tape → Tape
  | .add b => prep (start b) 715 (carrier 5 488)
  | .read b => prep (Index.base b) 1008 (carrier 7 718)
  | .reset d => program d

def span : List Op → Nat
  | [] => 0
  | o::v => o.span+span v

def ticks : List Op → Nat
  | [] => 0
  | o::v => o.ticks+ticks v

def eval : List Op → Nat → Nat
  | [],k => k
  | o::v,k => eval v (o.act k)

def pack : List Op → Tape → Tape
  | [],s => s
  | o::v,s => o.slot (pack v s)

structure Machine (x : Row) (n k : Nat) (s : Tape) : Prop where
  space : 2≤n
  live : Arrival x n 0 (29*k)
  west : West x n=s

variable {x : Row} {n k m p t w : Nat} {s : Tape} {o : Op} {b : Bool}

theorem common (l : 2≤n) (a : Arrival x n p (t+29*k))
    (g : West x n=preload (carrier p t) s) : Machine (frame x t) n k s := by
  refine ⟨l,ready a,?_⟩
  have h : Shows x n (carrier p t) := by
    intro r hr
    simp [carrier] at hr ⊢
    exact a.prior _ (by omega)
  have f := release l h g
  simp only [carrier,List.length_map,List.length_range] at f
  exact f

theorem initial {u : Trace} (e : West x n=prep w m u s) (j : Nat) (l : j<m) :
    x (-↑(n+j:Nat))=w.testBit j := by
  change West x n j=w.testBit j
  rw [e,prep,Rec.concat,if_pos l]

theorem Machine.add (h : Machine x n k ((Op.add b).slot s)) : Slot x n b 0 :=
  fun j l => initial h.west j l

theorem Machine.read (h : Machine x n k ((Op.read b).slot s)) : Index.FieldAt x n b 0 :=
  fun j l => initial h.west j l

theorem Machine.step (h : Machine x n k (o.slot s)) :
    Machine (frame x o.ticks) (n+o.span) (o.act k) s := by
  have hn := h.space
  cases o with
  | add b =>
    have a := h.live.next hn h.add
    rw [show 29*k+charge b=488+29*(k+b.toNat) by unfold charge;omega] at a
    exact common (by omega) a (farther h.west)
  | read b =>
    have a := Index.go h.live hn h.read
    rw [Nat.add_comm (29*k)] at a
    exact common (by omega) a (farther h.west)
  | reset d =>
    obtain ⟨a,u⟩ := test hn h.live h.west
    exact ⟨by omega,a,u⟩

theorem Machine.run (v : List Op) (h : Machine x n k (pack v s)) :
    Machine (frame x (ticks v)) (n+span v) (eval v k) s := by
  induction v generalizing x n k with
  | nil =>
    rw [ticks,Ruler.origin,span,Nat.add_zero,eval]
    exact h
  | cons o v ih =>
    rw [ticks,Ruler.add,span,←Nat.add_assoc,eval]
    exact ih (Machine.step (o:=o) h)

theorem Machine.peek (h : Machine x n k ((Op.read b).slot s)) (u : Nat) (l : u≤k)
    (op : Fan.Op) :
    frame x (29*u+Fan.age op) (Fan.site n op)=Fan.gate op (decide (u=k)) b := by
  have a := h.live
  rw [show 29*k=29*u+29*(k-u) by omega] at a
  have e : decide (k-u=0)=decide (u=k) := by
    by_cases f : u=k
    · simp [f]
    simp [f,show k-u≠0 by omega]
  rw [←e]
  exact Index.compute h.read h.space a op

end Rule30.LampStop.Carrier29.Rearm
