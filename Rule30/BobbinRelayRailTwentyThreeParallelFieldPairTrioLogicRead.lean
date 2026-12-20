import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrioLogicProgram

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
The logic state finishes in marker M0, possibly after some
pending pulses. On the ray just west of this carrier, tick five
gives the supplied output polarity XOR the nonzero predicate.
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

theorem transmit {q p : Bool} (g : Panel (tag q) (tag p) w m k)
    (hn : 2≤n) (h : Running x n i (!q)) (d : drop x n=w s) :
    Running x (n+m) (i+k) (!p) ∧ drop x (n+m)=s := by
  have e : drop (steps x (12*i)) n=w (fillTrace (stack i) s) := by
    rw [Repeat.before,show trace _ _ _=stack i from h.pulses,d,g.shift]
  obtain ⟨a,b⟩ := g.issue hn h.mark e
  have t := g.through h.pulses e
  refine ⟨⟨?_,?_⟩,g.after d⟩
  · rw [Distance,Nat.mul_add,steps_add,Nat.add_comm (12*i),Profile.join,reverse_cancel,
      show trace _ _ _=_ from a,show trace _ _ _=_ from t,Nat.add_comm i,←append_train]
  rw [Nat.mul_add,steps_add]
  exact b

private theorem preserve (k : Nat) (s : Tape) : fillTrace (stack k) s 0=s 0 := by
  have e (v : Tape) : fillTrace history v 0=v 0 := by
    simp only [show history=[cold,hot,hot,warm,cold,hot,hot,warm,hot,cold,cold,hot] by rfl,
      fillTrace,fill]
    cases v 0 <;> decide +kernel
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [stack,Twin.train,fill_append,e]
    exact ih

private theorem low (h : Future x n (Field.register false)) :
    steps x 5 n=x n := by
  have p : Future x n ((digits "02002").reverse++digits "201222") := h
  have e : trace (steps x 5) n 5=digits "02002" := (Live.split p).1
  have a := congrFun (Repeat.before x n 5) 0
  rw [drop,Nat.add_zero,e,show digits "02002"=[cold,hot,cold,cold,hot] by rfl] at a
  simp only [fillTrace,fill,drop,Nat.add_zero] at a
  cases q : x n <;> rw [q] at a <;> exact a

private theorem high (h : Distance x n 1) : steps x 5 n=(!x n) := by
  have p : Future x n ((digits "12002").reverse++digits "2201220") := h.future
  have e : trace (steps x 5) n 5=digits "12002" := (Live.split p).1
  have a := congrFun (Repeat.before x n 5) 0
  rw [drop,Nat.add_zero,e,show digits "12002"=[warm,hot,cold,cold,hot] by rfl] at a
  simp only [fillTrace,fill,drop,Nat.add_zero] at a
  cases q : x n <;> rw [q] at a <;> exact a

theorem output (h : Running x n (i+k) false) :
    steps x (12*i+5) n=(x n ^^ decide (0<k)) := by
  have e := congrFun (Repeat.before x n (12*i)) 0
  rw [show trace _ _ _=stack i from h.pulses.split.1,preserve,drop,drop,Nat.add_zero] at e
  rw [steps_add]
  have t := h.delay
  cases k with
  | zero => rw [low (show Future (steps x (12*i)) n (Field.register false) from t.mark.future),e];simp
  | succ k =>
    rw [Nat.add_comm k 1] at t
    rw [high t.pulses.split.1,e]
    simp

end Logic

end Trio

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
