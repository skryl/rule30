import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairFiveLeverRun
import Rule30.BobbinRelayRailTwentyThreeParallelFieldWritePin

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
A passive field record can also be a 34-ray junction.
Composition propagates the exact pulse count, the whole marker
and the remaining tape at the later cut.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Trio

variable {u v z : Trace} {w y : Tape → Tape} {m l j : Nat}

structure Panel (u v : Trace) (w : Tape → Tape) (m k : Nat) : Prop where
  shift : ∀s i,fillTrace (stack i) (w s)=w (fillTrace (stack i) s)
  tail : ∀s,drop (w s) m=s
  through : ∀{x s : Tape} {n i : Nat},Distance x n i → drop (steps x (12*i)) n=w s → Distance x (n+m) i
  issue : ∀{x s : Tape} {n : Nat},2≤n → Mark x n u → drop x n=w s →
    Distance x (n+m) k ∧ Mark (steps x (12*k)) (n+m) v

theorem Panel.after (a : Panel u v w m k) (d : drop x n=w s) :
    drop x (n+m)=s := by rw [Rec.split,d,a.tail]

theorem Panel.follow (a : Panel u v w m k) (c : Panel v z y l j) :
    Panel u z (fun s => w (y s)) (m+l) (k+j) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro s i
    rw [a.shift,c.shift]
  · intro s
    rw [Rec.split,a.tail,c.tail]
  · intro x s n i t e
    rw [←Nat.add_assoc]
    exact c.through (a.through t e) (a.after e)
  intro x s n hn h e
  obtain ⟨g,p⟩ := a.issue hn h e
  have f : drop (steps x (12*k)) (n+m)=y (fillTrace (stack k) s) := by
    rw [Repeat.before,show trace _ _ _=stack k from g,a.after e,c.shift]
  obtain ⟨q,r⟩ := c.issue (by omega) p f
  have t := c.through g f
  rw [←Nat.add_assoc]
  refine ⟨?_,by rw [Nat.mul_add,steps_add];exact r⟩
  rw [Distance,Nat.mul_add,steps_add,Nat.add_comm (12*k),Profile.join,reverse_cancel,
    show trace _ _ _=_ from q,show trace _ _ _=_ from t,Nat.add_comm k,←append_train]

theorem plain {a : Bool} (f : Works u v [a] k) :
    Panel u v (prefixTape [a]) (extent a) k := by
  have l : width [a]=extent a := by simp [width]
  rw [←l]
  refine ⟨fun _ _ => shiftStock _ _ _,?_,?_,?_⟩
  · intro s
    funext i
    exact Field.late _ _ _
  · intro x s n i h d
    exact Field.across h d
  intro x s n hn h d
  exact Field.packet f hn h d

theorem junction {d : Bool}
    (f : ∀{x : Tape} {n : Nat},2≤n → Mark x n u → Window x n 34 (Write.code d).testBit →
      Mark x (n+34) ((stack k).reverse++v)) :
    Panel u v (Write.load d) 34 k := by
  refine ⟨?_,fun s => Rec.tail _ _ _,?_,?_⟩
  · intro s i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [stack,Twin.train,fill_append,←show stack i=Twin.train history [] i from rfl,ih]
      have g := Repeat.packed history (Write.load d (fillTrace history (fillTrace (stack i) s)))
      rw [Write.passive,Repeat.unpacked] at g
      exact g
  · intro x s n i h e
    rw [Write.load] at e
    have g := (Write.locked d).periods (Stage.unpack e).1 i (by rw [At,train_size];exact h)
    rw [At,train_size] at g
    exact g
  intro x s n hn h e
  rw [Write.load] at e
  obtain ⟨p,q⟩ := Live.split (f hn h (Stage.unpack e).1).future
  rw [At,stack,train_size] at p
  rw [stack,train_size] at q
  exact ⟨p,⟨q⟩⟩

end Trio

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
