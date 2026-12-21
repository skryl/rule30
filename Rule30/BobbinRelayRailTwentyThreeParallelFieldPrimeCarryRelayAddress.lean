import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayRun

/-!
An observer fixed in space reaches a new field in 744 ticks. On every
pass the same field uses 528 ticks to advance its marker, so the count
at the observer drops by eighteen. No new data are written at a pass.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

namespace Field.Pair.Prime.SixPulse.Command
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s y a : Tape} {n i j k l m r t : Nat} {b d u : Bool}

private def enter (b : Bool) : List Hop :=
  if b then [
    ⟨1,[],digits "2021212201220"⟩,
    ⟨1,[],second true true⟩]
  else [
    ⟨0,[],digits "200212201221200212212012201220"⟩,
    ⟨2,[],second false false⟩]

theorem launch (b : Bool) :
    Trio.Panel (prolonged (!b)) (pattern (label b)) (tape latch) 240 14 := by
  have p : Trio.Panel (prolonged (!b)) (second b b) (tape [0,1]) 34 2 := by
    cases b
    · exact verify (ts:=[0,1]) (gs:=enter false) (by decide +kernel)
    · exact verify (ts:=[0,1]) (gs:=enter true) (by decide +kernel)
  exact p.follow (store b b)

theorem period (b d : Bool) :
    Trio.Panel (prolonged (!b)) (prolonged b) (tape (field d)) 744 44 := by
  have e : tape (field d)=fun s => tape latch (tape (gate d) (block s)) := by
    funext s
    rw [field,tape_append,tape_append]
    rfl
  rw [e]
  exact (launch b).follow ((select b d).follow (toggle b d))

structure Waiting (x : Tape) (n k : Nat) (b : Bool) (a : Tape) (i : Nat) : Prop where
  pulses : Distance x n k
  live : Mark (steps x (12*k)) n (prolonged (!b))
  data : drop x n=stream a i

theorem Waiting.ready (h : Waiting x n k b a i) :
    Ready (steps x (12*k)) n b a i := by
  refine ⟨h.live,?_⟩
  rw [Repeat.before,show trace _ _ _=stack k from h.pulses,h.data,unchanged]

theorem Waiting.pass (hn : 2≤n) (h : Waiting x n k b a i) :
    Waiting x (n+744) (k+44) (!b) a (i+1) := by
  have p := period b (a i)
  have d := h.ready.data.trans (advance a i)
  obtain ⟨v,c⟩ := p.issue hn h.live d
  have g := p.through h.pulses d
  refine ⟨?_,?_,p.after (h.data.trans (advance a i))⟩
  · rw [Distance,Nat.mul_add,steps_add,Nat.add_comm (12*k),Profile.join,reverse_cancel,
      show trace _ _ _=_ from v,show trace _ _ _=_ from g,Nat.add_comm k 44,append_train]
  rw [Nat.mul_add,steps_add,Bool.not_not]
  exact c

theorem Waiting.many (hn : 2≤n) (h : Waiting x n k b a i) (j : Nat) :
    Waiting x (n+744*j) (k+44*j) (phase b j) a (i+j) := by
  induction j with
  | zero =>
    have e : phase b 0=b := by cases b <;> rfl
    simpa only [Nat.mul_zero,Nat.add_zero,e] using h
  | succ j ih =>
    rw [Nat.mul_succ,Nat.mul_succ,phase_succ,←Nat.add_assoc,←Nat.add_assoc,←Nat.add_assoc]
    exact Waiting.pass (by omega) ih

theorem Waiting.consume (h : Waiting x n (k+l) b a i) :
    Waiting (steps x (12*k)) n l b a i := by
  refine ⟨h.pulses.split.2,?_,?_⟩
  · rw [←steps_add,←Nat.mul_add]
    exact h.live
  rw [Repeat.before,show trace _ _ _=stack k from h.pulses.split.1,h.data,unchanged]

theorem Waiting.cross (hn : 2≤n) (h : Waiting x n (18+k) b a i) :
    Waiting (steps x 744) (n+744) k (!b) a (i+1) := by
  have f := Waiting.pass hn h
  rw [show 18+k+44=62+k by omega] at f
  obtain ⟨g,p⟩ := f.pulses.split
  refine ⟨p,?_,?_⟩
  · rw [←steps_add]
    have e := f.live
    rw [Nat.mul_add] at e
    exact e
  rw [Repeat.before,show trace _ _ _=stack 62 from g,f.data,unchanged]

theorem Waiting.walk (hn : 2≤n) (h : Waiting x n k false a 0) (l : 18*j≤k) :
    Waiting (steps x (744*j)) (n+744*j) (k-18*j) (parity j) a j := by
  induction j with
  | zero =>
    simpa only [Nat.mul_zero,Nat.add_zero,Nat.sub_zero] using h
  | succ j ih =>
    have g := ih (by omega)
    rw [show k-18*j=18+(k-18*(j+1)) by omega] at g
    have e : parity (j+1)=(!parity j) := by
      simpa [phase] using phase_succ false j
    rw [Nat.mul_succ 744,steps_add,←Nat.add_assoc,e]
    exact Waiting.cross (by omega) g

def tick (k : Nat) := 744*(k/18)+12*(k%18)
def ray (n k : Nat) := n+744*(k/18)

theorem Waiting.arrive (hn : 2≤n) (h : Waiting x n k false a 0) :
    Ready (steps x (tick k)) (ray n k) (parity (k/18)) a (k/18) := by
  have p := (Waiting.walk hn h (show 18*(k/18)≤k by omega)).ready
  rw [←steps_add,show k-18*(k/18)=k%18 by omega] at p
  exact p

end Field.Pair.Prime.SixPulse.Command

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
