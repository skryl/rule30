import Rule30.BobbinLogicTailPrimeFingerBoard

/-!
Each counted instruction preserves the five-state register, changes an
unbounded delay by one on exactly one selected state and retains the
entire next instruction. A regular Finger instruction acts on the same
register without changing the count.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan

namespace Field.Pair.Prime.Weight
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Finger (Part)

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 2048

variable {x s : Tape} {n i d j k : Nat} {a b : Fin 5} {v : Trace}
  {u : Tape → Tape}

structure State (x : Tape) (n i : Nat) (a : Fin 5) : Prop where
  pulses : Distance x n i
  marker : Mark (steps x (12*i)) n (pattern a)

theorem State.delay (h : State x n (i+j) a) :
    State (steps x (12*i)) n j a := by
  refine ⟨h.pulses.split.2,?_⟩
  rw [←steps_add,←Nat.mul_add]
  exact h.marker

theorem cross (p : Trio.Panel (pattern a) v u j k)
    (hn : 2≤n) (h : State x n i a) (l : drop x n=u s) :
    Distance x (n+j) (i+k) ∧ Mark (steps x (12*(i+k))) (n+j) v := by
  have e : drop (steps x (12*i)) n=u (fillTrace (stack i) s) := by
    rw [Repeat.before,show trace _ _ _=_ from h.pulses,l]
    exact p.shift _ _
  obtain ⟨g,m⟩ := p.issue hn h.marker e
  constructor
  · rw [Distance,Nat.mul_add,steps_add,Nat.add_comm (12*i),Profile.join,reverse_cancel,
      show trace _ _ _=_ from g,show trace _ _ _=_ from p.through h.pulses e,
      Nat.add_comm i k,append_train]
  · rw [Nat.mul_add,steps_add]
    exact m

theorem move {r : Nat} (p : Trio.Panel (pattern a) (pattern b) u j k)
    (hn : 2≤n) (h : State x n i a) (l : drop x n=u (reserve d s))
    (e : i+k=d+r) : State (steps x (12*d)) (n+j) r b ∧ drop (steps x (12*d)) (n+j)=s := by
  have q := cross p hn h l
  rw [e] at q
  exact ⟨State.delay ⟨q.1,q.2⟩,by
    rw [Repeat.before,show trace _ _ _=_ from (Distance.split q.1).1,
      p.after l,reserve,stack,Repeat.packed]⟩

inductive Op where
  | read
  | pin (b : Bool)
  | inc (state : Fin 5)
  | dec (state : Fin 5)
  deriving Repr

namespace Op
open Finger.Part

private abbrev A := old false
private abbrev B := old true
private abbrev P := Part.set true
private abbrev Q := Part.set false

def code : Op → List Part
  | .read => [z,A,A,z,A,A]
  | .pin b => Finger.program b
  | .inc 0 => [z,.x,z,B,A,z,P,.x,.x,.x,B]
  | .inc 1 => [.x,z,B,A,z,P,.x,.x,.x,B,z]
  | .inc 2 => [B,A,z,P,.x,.x,.x,B,z,.x,z]
  | .inc 3 => [A,z,P,.x,.x,.x,B,z,.x,z,B]
  | .inc _ => [.x,.x,B,z,.x,z,B,A,z,P,.x]
  | .dec 0 => [.x,.x,B,B,z,.x,.x,B,Q,P]
  | .dec 1 => [.x,B,B,z,.x,.x,B,Q,P,.x]
  | .dec 2 => [.x,.x,B,Q,P,.x,.x,B,B,z]
  | .dec 3 => [.x,B,Q,P,.x,.x,B,B,z,.x]
  | .dec _ => [B,Q,P,.x,.x,B,B,z,.x,.x]

def cost : Op → Nat
  | .read => 518
  | .pin _ => 565
  | .inc _ => 762
  | .dec _ => 693

def width : Op → Nat
  | .read => 8912
  | .pin _ => 9586
  | .inc _ => 12940
  | .dec _ => 11788

def next : Op → Fin 5 → Fin 5
  | .pin b,a => Finger.update b a
  | _,a => a

def add : Op → Fin 5 → Nat
  | .inc b,a => if a=b then 1 else 0
  | _,_ => 0

def sub : Op → Fin 5 → Nat
  | .dec b,a => if a=b then 1 else 0
  | _,_ => 0

def legal (p : Op) (a : Fin 5) (i : Nat) := p.sub a≤i

def value (p : Op) (a : Fin 5) (i : Nat) := i+p.add a-p.sub a

def tiles (p : Op) := p.code.flatMap Finger.word
def load (p : Op) (s : Tape) := tape p.tiles (reserve p.cost s)

theorem timing (p : Op) (a : Fin 5) :
    Finger.delay p.code a+p.sub a=p.cost+p.add a ∧
      Finger.apply p.code a=p.next a := by
  cases p <;> decide +revert +kernel

private def area : Part → Nat
  | .x => 690
  | .z => 1328
  | .set _ => 1504
  | .old _ => 1564

theorem span_tiles (p : Op) : span p.tiles=p.width := by
  have ha : ∀q,span (Finger.word q)=area q := by
    rintro (_|_|b|b)
    · rfl
    · rfl
    · exact Finger.span_switch b
    · exact Switch.span_switch b
  have hw (w : List Part) : span (w.flatMap Finger.word)=(w.map area).sum := by
    induction w with
    | nil => rfl
    | cons c w ih =>
      rw [List.flatMap_cons,span_append,ha,ih,List.map_cons,List.sum_cons]
  rw [tiles,hw]
  cases p <;> decide +revert +kernel

theorem step (p : Op) (hn : 2≤n) (h : State x n i a) (l : drop x n=p.load s)
    (r : p.legal a i) :
    State (steps x (12*p.cost)) (n+p.width) (p.value a i) (p.next a) ∧
      drop (steps x (12*p.cost)) (n+p.width)=s := by
  obtain ⟨t,u⟩ := p.timing a
  have g := Finger.compose p.code a
  rw [u,←tiles,span_tiles] at g
  exact move g hn h l (by unfold value;unfold legal at r;omega)

end Op
end Field.Pair.Prime.Weight
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
