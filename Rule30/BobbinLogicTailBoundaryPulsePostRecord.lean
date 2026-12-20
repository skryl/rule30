import Rule30.BobbinLogicTailBoundaryPulsePostAnd

/-! A common trailer closes the operand test on the original
fence alphabet. A match replaces the pulse count by 54. Every
earlier unmatched record contributes one 56-pulse clock cycle.
A stream with no match preserves all incoming idle prefixes. -/
namespace Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Post
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open Three (western)
open Ruler (frame)
open Twin.Stage
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
set_option Elab.async false

namespace Request
variable {x s : Tape} {n i k : Nat} {o : Op}

structure Message (x : Tape) (n k : Nat) : Prop where
  pulses : Distance x n k
  endMark : Mark (steps x (12*k)) n fence

theorem Message.trace (h : Message x n k) :
    Future x n ((stack k).reverse++fence) := by
  apply h.pulses.future.join
  rw [List.length_reverse,stack,train_size]
  exact h.endMark.future

theorem carry (hn : 2≤n) (p : hit o=false) (h : Message x n i)
    (d : drop x n=load o s) : Running x (n+166) (i+9) true := by
  have q := catchFence hn p h.endMark (restore p h.pulses d)
  exact ⟨by
    rw [Distance,Nat.mul_add,steps_add,Nat.add_comm (12*i),Profile.join,reverse_cancel,
      show trace _ _ _=_ from q.pulses,show trace _ _ _=_ from pass p h.pulses d,
      Nat.add_comm i 9,append_train],
    by rw [Nat.mul_add,steps_add];exact q.mark⟩

def trailer := Reset.route++(Wake.gain++(Wake.gain++Wake.gain))
theorem wide : Field.width trailer=810 := rfl

theorem closes : Works (Field.register true) fence trailer 47 :=
  Works.follow (Reset.recode true) (Works.follow (Meet.carried true)
    (Works.follow (Meet.carried true) (Meet.carried true)))

theorem finish (hn : 2≤n) (h : Running x n i true)
    (d : drop x n=prefixTape trailer s) : Message x (n+810) (i+47) := by
  have t : drop (steps x (12*i)) n=prefixTape trailer (fillTrace (stack i) s) := by
    rw [Repeat.before,show trace _ _ _=_ from h.pulses,d]
    exact shiftStock _ _ _
  obtain ⟨g,y⟩ := packet closes hn h.mark t
  rw [←wide]
  constructor
  · rw [Distance,Nat.mul_add,steps_add,Nat.add_comm (12*i),Profile.join,reverse_cancel,
      show trace _ _ _=_ from g,across h.pulses t,Nat.add_comm i 47,append_train]
  · rw [Nat.mul_add,steps_add]
    exact y

def record (o : Op) (s : Tape) := load o (prefixTape trailer s)

theorem outer (d : drop x n=record o s) :
    drop x (n+166)=prefixTape trailer s := (Stage.unpack d).2

theorem exit (d : drop x n=record o s) : drop x (n+976)=s := by
  have u := endStock (outer d)
  rw [wide,Nat.add_assoc] at u
  exact u

theorem launch (hn : 2≤n) (p : hit o=true) (q : Distance x n 8)
    (d : drop x n=record o s) : Message x (n+976) 54 := by
  have g := finish (by omega) (fire hn p q d) (outer d)
  rw [Nat.add_assoc] at g
  exact g

theorem advance (hn : 2≤n) (p : hit o=false) (q : Message x n k)
    (d : drop x n=record o s) : Message x (n+976) (k+56) := by
  have g := finish (by omega) (carry hn p q d) (outer d)
  rw [Nat.add_assoc,Nat.add_assoc] at g
  exact g

theorem idle (p : hit o=false) (q : Distance x n k) (d : drop x n=record o s) :
    Distance x (n+976) k := by
  have u := Repeat.before x (n+166) (12*k)
  rw [show trace _ _ _=_ from pass p q d,outer d] at u
  have g := Field.across (pass p q d) (u.trans (shiftStock _ _ _))
  rw [wide,Nat.add_assoc] at g
  exact g

end Request
end Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Post
