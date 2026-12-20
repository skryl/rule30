import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrioLogicStoreFlowCheck

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
One live control bit, one unsigned operand, independent Boolean next state and signed unit update of an unbounded counter.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Trio

variable {u v z : Trace} {w y : Tape → Tape} {m l j : Nat}

namespace Logic

variable {α : Type}

namespace Store

namespace Flow

namespace Project

variable {a c : Bool}

theorem raw (f : Function) (hn : 2≤n) (h : Meter.State x n i p)
    (d : drop x n=select f s) :
    Running x (n+254) (i+14) (f p) ∧ drop x (n+254)=s := by
  have g := write f p
  have e : drop (steps x (12*i)) n=select f (fillTrace (stack i) s) := by
    rw [Repeat.before,show trace _ _ _=stack i from h.initial,d,g.shift]
  obtain ⟨r,q⟩ := g.issue hn h.launch e
  have t := g.through h.initial e
  refine ⟨⟨?_,?_⟩,g.after d⟩
  · rw [Distance,Nat.mul_add,steps_add,Nat.add_comm (12*i),Profile.join,reverse_cancel,
      show trace _ _ _=_ from r,show trace _ _ _=_ from t,Nat.add_comm i,←append_train]
  rw [Nat.mul_add,steps_add]
  exact q

end Project

structure Op where
  charge : Bits → Fin 3
  next : Bits → Bool

def Op.key (o : Op) : Meter.Key := ⟨true,o.charge⟩
def Op.bit (o : Op) (p : Bits) := o.next (!p.2,p.1)
def Op.allowed (o : Op) (i : Nat) (a b : Bool) := 1≤i+(o.charge (a,b)).val
def Op.update (o : Op) (i : Nat) (a b : Bool) := i+(o.charge (a,b)).val-1
def Op.raw (o : Op) (b : Bool) (s : Tape) :=
  layout b (prefixTape o.key.word (Project.select o.bit s))
def Op.stock (o : Op) (b : Bool) (s : Tape) := o.raw b (reserve 303 s)

variable {a c : Bool}

theorem Op.correct (o : Op) (p : Bits) : o.bit (o.key.move p)=o.next p := by
  obtain ⟨a,b⟩ := p
  simp [bit,key,Meter.Key.move,Meter.spin]

theorem Op.issue (o : Op) (hn : 2≤n) (h : Running x n i a) (d : drop x n=o.raw b s) :
    Running x (n+5308) (i+302+(o.charge (a,b)).val) (o.next (a,b)) ∧
    drop x (n+5308)=s := by
  rw [raw] at d
  obtain ⟨u,t⟩ := pair hn h d
  have q := o.key.raw (by omega) u t
  have e := endStock t
  rw [o.key.footprint] at e
  have g := Project.raw o.bit (by omega) q e
  rw [o.correct,show i+188+o.key.gain (a,b)+14=i+302+(o.charge (a,b)).val by
      unfold Meter.Key.gain key;dsimp;omega] at g
  exact g

theorem Op.step (o : Op) (hn : 2≤n) (h : Running x n i a)
    (d : drop x n=o.stock b s) (l : o.allowed i a b) :
    Running (steps x 3636) (n+5308) (o.update i a b) (o.next (a,b)) ∧
    drop (steps x 3636) (n+5308)=s := by
  rw [stock] at d
  obtain ⟨u,t⟩ := o.issue hn h d
  rw [show i+302+(o.charge (a,b)).val=303+o.update i a b by
        unfold allowed at l;unfold update;omega] at u
  have q : trace (steps x 3636) (n+5308) 3636=stack 303 := u.pulses.split.1
  exact ⟨u.delay,by rw [Repeat.before,q,t,reserve,Repeat.packed]⟩

end Flow

end Store

end Logic

end Trio

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
