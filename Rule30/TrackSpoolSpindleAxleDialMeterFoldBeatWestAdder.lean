import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestThreeFeed
import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestGauge

/-!
A four-cell full adder. The only data pulses are the two independent
operand complements. After four ticks the output ray contains the sum.
The remaining two ticks reuse that actual bit to generate the carry.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder
open Carrier (ray)
open Commands (Op)
set_option maxRecDepth 4700
set_option maxHeartbeats 1550000

abbrev Digit := Bool × Bool
abbrev Bits := Bool × Bool × Bool × Bool

def acc (c : Bool) : Bits := (false,false,false,c)
def head (p : Digit) : List Op := [(false,!p.1),(false,false),(false,!p.2),(true,true)]
def tail : List Op := [(false,true),(true,true)]
def pulses (p : Digit) := head p ++ tail
def plus (p : Digit) (c : Bool) := p.1 ^^ p.2 ^^ c
def carry (p : Digit) (c : Bool) := decide (2≤p.1.toNat+p.2.toNat+c.toNat)
def bit (r : Bits) := r.2.2.2
def set (r : Bits) (v : Bool) : Bits := (r.1,r.2.1,r.2.2.1,v)
def update (p : Digit) (v : Bool) := if p.1=p.2 then p.1 else !v

def step (r : Bits) (q : Op) : Bits :=
  (localRule q.1 q.2 r.1,localRule q.2 r.1 r.2.1,
   localRule r.1 r.2.1 r.2.2.1,localRule r.2.1 r.2.2.1 r.2.2.2)
def mid (p : Digit) (c : Bool) := (head p).foldl step (acc c)

theorem table : ∀p c,
    bit (mid p c)=plus p c ∧ tail.foldl step (mid p c)=acc (carry p c) ∧
    (∀v,tail.foldl step (set (mid p c) v)=acc (update p v)) ∧
    p.1.toNat+p.2.toNat+c.toNat=(plus p c).toNat+2*(carry p c).toNat := by
  rintro ⟨a,d⟩
  revert a d
  decide +kernel

structure Ready (x : Row) (w : List Op) (r : Bits) : Prop where
  left : Carrier.Agree 0 x (Three.tape w)
  a : x 1=r.1
  b : x 2=r.2.1
  d : x 3=r.2.2.1
  result : x 4=bit r

variable {x : Row} {r : Bits} {w l : List Op} {q : Op} {t : Nat} {p : Digit} {c : Bool}

theorem Ready.pair (h : Ready x (q::w) r) : Commands.pair x 0=q := by
  rw [show Commands.pair x 0=Commands.pair (Commands.undo q (Three.tape w)) 0 by
    unfold Commands.pair;rw [h.left _ (by decide),h.left _ (by decide)];rfl,
    Commands.prepared,Commands.back]

theorem Ready.next (h : Ready x (q::w) r) : Ready (ray x 1) w (step r q) := by
  have z := h.left
  rw [Three.tape] at z
  have a : x (-1)=q.1 := congrArg Prod.fst h.pair
  have b : x 0=q.2 := congrArg Prod.snd h.pair
  have f (i : Int) : ray x 1 i=localRule (x (i-2)) (x (i-1)) (x i) := by
    rw [Carrier.advance];simp [ray,Rule30.run]
  have out {a b c d e f : Bool} (i : a=d) (j : b=e) (k : c=f) :
      localRule a b c=localRule d e f := by rw [i,j,k]
  refine ⟨fun j l => (z.after _ _ l).trans (Commands.advance_undo q _ _ l),?_,?_,?_,?_⟩
  · exact (f _).trans (out a b h.a)
  · exact (f _).trans (out b h.a h.b)
  · exact (f _).trans (out h.a h.b h.d)
  · exact (f _).trans (out h.b h.d h.result)

theorem Ready.run (h : Ready x (l++w) r) :
    Ready (ray x l.length) w (l.foldl step r) := by
  induction l generalizing x r with
  | nil => rwa [List.length_nil,List.foldl_nil,show ray x 0=x by funext i;simp [ray,Rule30.run]]
  | cons q l ih =>
    rw [List.length_cons,List.foldl_cons,show l.length+1=1+l.length by omega,Carrier.add]
    exact ih h.next

theorem Ready.replace (h : Ready (ray x t) w r) (v : Bool) :
    Ready (ray (alter x t 4 v) 0) w (set r v) := by
  have z := sites x t 4 v
  exact ⟨fun i l=>(z.2 i (by omega)).trans (h.left i l),
    (z.2 _ (by decide)).trans h.a,(z.2 _ (by decide)).trans h.b,
    (z.2 _ (by decide)).trans h.d,z.1⟩

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder
