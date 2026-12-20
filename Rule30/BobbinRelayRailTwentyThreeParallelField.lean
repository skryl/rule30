import Rule30.BobbinRelayRailTwentyThreeParallelRippleExterior

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Two literal records at the 12-tick clock. The unread suffix can
consist of any sequence of these records as long as it is fixed by
one complete pulse. The carry and arithmetic states are trit prefixes
of the actual orbit at their boundary.
-/

namespace Field
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

def extent (b : Bool) := if b then 20 else 14
def raw (b : Bool) : Nat := if b then 0xf8ba8 else 0x3e28
def width : List Bool → Nat
  | [] => 0
  | b::t => extent b+width t

def prefixTape : List Bool → Tape → Tape
  | [],s => s
  | b::t,s => Rec.concat (raw b).testBit (extent b) (prefixTape t s)

def Stable (s : Tape) := Repeat.unscan history s=s

structure Mark (x : Tape) (n : Nat) (u : Trace) : Prop where
  future : Future x n u

def Works (u v : Trace) (w : List Bool) (k : Nat) :=
  ∀ {x s : Tape} {n : Nat}, 2≤n → Mark x n u → drop x n=prefixTape w s → Stable s →
    (Mark (steps x (12*k)) (n+width w) v ∧ drop (steps x (12*k)) (n+width w)=s) ∧
    trace (steps x (12*k)) (n+width w) (12*k)=Twin.train history [] k

theorem locked (b : Bool) : Steady history history (raw b) (extent b) := by
  cases b <;> apply steady <;> decide +kernel

theorem passive (b : Bool) (s : Tape) :
    Repeat.unscan history (Rec.concat (raw b).testBit (extent b) s)=
    Rec.concat (raw b).testBit (extent b) (Repeat.unscan history s) := by
  have e := locked b
  rw [Race.Guard.Stable.unpack e.1]
  have equal : ∀i<extent b,(raw b).testBit i=fillTrace history (raw b).testBit i :=
    fun i hi => (e.2 ⟨i,hi⟩).symm
  funext i
  rw [Rec.concat,Rec.concat]
  split
  · have g := Zero.Cycle.undo equal history i (by assumption)
    rw [Repeat.unpacked] at g
    exact g
  rfl

variable {x s : Tape} {n k l : Nat} {u v z : Trace} {w r : List Bool} {b : Bool}

theorem prepend (w : List Bool) (d : Stable s) : Stable (prefixTape w s) := by
  unfold Stable
  induction w with
  | nil => exact d
  | cons b w ih => rw [prefixTape,passive,ih]

theorem cycle (d : Stable s) (k : Nat) : fillTrace (Twin.train history [] k) s=s := by
  have v := Repeat.packed history s
  rw [show Repeat.unscan history s=s from d] at v
  induction k with
  | zero => rfl
  | succ k ih => rw [Twin.train,fill_append,ih,v]

theorem train_size (k : Nat) : (Twin.train history [] k).length=12*k := by
  rw [Twin.train_len,show history.length=12 by rfl,List.length_nil,Nat.add_zero]

theorem across (h : trace x n (12*k)=Twin.train history [] k) (d : drop x n=prefixTape r s) :
    trace x (n+width r) (12*k)=Twin.train history [] k := by
  induction r generalizing n with
  | nil => exact h
  | cons b r ih =>
    rw [prefixTape] at d
    obtain ⟨v,e⟩ := Stage.unpack d
    have g := (locked b).periods v k (by rw [At,train_size];exact h)
    rw [At,train_size] at g
    rw [width,←Nat.add_assoc]
    exact ih g e

theorem past_irrelevant (h : 4≤u.length) (l w : Nat) (a r : Trace) :
    examine l w a u v=examine l w r u v := by
  match u with
  | [] | [_] | [_,_] | [_,_,_] => simp at h
  | p::q::b::c::s =>
    match v with
    | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_ => rfl

def verifies (u v : Trace) (b : Bool) (k : Nat) :=
  decide (4≤u.length) && examine (extent b-2) (raw b) (history.take 4) u ((Twin.train history [] k).reverse++v)

theorem single (e : verifies u v b k=true) : Works u v [b] k := by
  intro x s n hn h d a
  rw [prefixTape,prefixTape] at d
  obtain ⟨p,t⟩ := Stage.unpack d
  have m : extent b-2+2=extent b := by cases b <;> rfl
  rw [verifies,Bool.and_eq_true,decide_eq_true_eq] at e
  have z := e.2
  rw [past_irrelevant e.1 _ _ _ (trace x n 4)] at z
  have f := examine_ok (w:=raw b) (l:=extent b-2) hn (by rw [m];exact p) rfl h.future z
  rw [m] at f
  obtain ⟨g,y⟩ := Live.split f
  have len := train_size k
  rw [At,len] at g
  rw [len] at y
  rw [width,width,Nat.add_zero]
  refine ⟨⟨⟨y⟩,?_⟩,g⟩
  rw [Repeat.before,g,t,cycle a]

theorem Works.follow (f : Works u v w k) (g : Works v z r l) :
    Works u z (w++r) (k+l) := by
  intro x s n hn h d a
  have e : prefixTape (w++r) s=prefixTape w (prefixTape r s) := by
    clear f d
    induction w with
    | nil => rfl
    | cons b w ih => simp only [List.cons_append,prefixTape,ih]
  rw [e] at d
  obtain ⟨⟨p,t⟩,prior⟩ := f hn h d (prepend _ a)
  have q : width (w++r)=width w+width r := by
    clear d p t f e prior
    induction w with
    | nil => simp [width]
    | cons b w ih => simp [width,ih,Nat.add_assoc]
  rw [q,Nat.mul_add,steps_add,←Nat.add_assoc]
  obtain ⟨finished,recent⟩ := g (by omega) p t a
  refine ⟨finished,?_⟩
  rw [Nat.add_comm (12*k) (12*l),Profile.join,reverse_cancel,recent,across prior t,
      Nat.add_comm k l,append_train]

end Field

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
