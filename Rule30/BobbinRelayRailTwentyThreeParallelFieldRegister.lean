import Rule30.BobbinRelayRailTwentyThreeParallelFieldDebit
import Rule30.BobbinRelayRailTwentyThreeParallelFieldStream

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
An unbounded register on the same orbit as the carry. A value i
means exactly i leading twelve-tick pulses before the carry marker.
Every command advances a nominal 540 ticks. Its actual marker time
also includes the newly calculated pulse delay.
-/

namespace Field
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

def Distance (x : Tape) (n i : Nat) :=
  trace (steps x (12*i)) n (12*i)=Twin.train history [] i

structure Running (x : Tape) (n i : Nat) (c : Bool) : Prop where
  pulses : Distance x n i
  mark : Mark (steps x (12*i)) n (register c)

variable {x s : Tape} {n i j k : Nat} {c a b : Bool} {op : Mode} {w : List Bool}

theorem Distance.split (h : Distance x n (i+j)) :
    Distance x n i ∧ Distance (steps x (12*i)) n j := by
  rw [Distance,Nat.mul_add,steps_add,Nat.add_comm (12*i),Profile.join,reverse_cancel,
    Nat.add_comm i j,append_train] at h
  have g := List.append_inj h ((size _ _ _).trans (train_size j).symm)
  exact ⟨g.2,g.1⟩

theorem Distance.stock (h : Distance x n i) (d : drop x n=s) (v : Stable s) :
    drop (steps x (12*i)) n=s := by
  rw [Repeat.before,show trace _ _ _=_ from h,d,cycle v]

theorem Running.delay (h : Running x n (i+j) c) :
    Running (steps x (12*i)) n j c := by
  refine ⟨h.pulses.split.2,?_⟩
  rw [←steps_add,←Nat.mul_add]
  exact h.mark

theorem transfer (f : Works (register c) (register b) w k)
    (hn : 2≤n) (h : Running x n i c)
    (d : drop x n=prefixTape w s) (v : Stable s) :
    Running x (n+width w) (i+k) b := by
  have t := h.pulses.stock d (prepend _ v)
  obtain ⟨⟨y,_⟩,g⟩ := f hn h.mark t v
  constructor
  · rw [Distance,Nat.mul_add,steps_add,Nat.add_comm (12*i),Profile.join,reverse_cancel,g,
      across h.pulses t,Nat.add_comm i k,append_train]
  · rw [Nat.mul_add,steps_add]
    exact y

def update (i : Nat) : Mode → Bool → Nat
  | .hold,_ => i
  | .down,v => i-v.toNat
  | .up,v => i+v.toNat

def Legal (i : Nat) (op : Mode) (v : Bool) := op=.down → v=true → 0<i

theorem balance {v : Bool} (l : Legal i op v) :
    i+(29+delay op v)=45+update i op v := by
  cases op <;> cases v <;> simp [Legal,delay,update] at * <;> omega

theorem next (hn : 2≤n) (h : Running x n i c)
    (d : drop x n=prefixTape (command a b op) s) (v : Stable s)
    (l : Legal i op (sum c a b)) :
    Running (steps x 540) (n+800) (update i op (sum c a b)) (Parallel.carry c a b) ∧
    drop (steps x 540) (n+800)=s := by
  have g := transfer (execute c a b op) hn h d v
  rw [(shape a b op).2,balance l] at g
  refine ⟨g.delay,g.pulses.split.1.stock ?_ v⟩
  funext j
  change x (n+800+j)=s j
  rw [Nat.add_assoc]
  change drop x n (800+j)=s j
  rw [d,←(shape a b op).2,late]

theorem result (hn : 2≤n) (h : Running x n i c)
    (d : drop x n=prefixTape (command a b op) s) (v : Stable s) :
    steps x (12*i+351) (n+507)=sum c a b := by
  have t := h.pulses.stock d (prepend _ v)
  rw [command,pack] at t
  obtain ⟨⟨y,_⟩,_⟩ := Works.follow (readFirst c a) (readSecond c a b)
    hn h.mark t (prepend _ v)
  rw [count,(spans a b).1,(spans a b).2.1] at y
  rw [steps_add,show 351=348+3 by decide,steps_add]
  exact measure (n:=n+507) y

end Field

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
