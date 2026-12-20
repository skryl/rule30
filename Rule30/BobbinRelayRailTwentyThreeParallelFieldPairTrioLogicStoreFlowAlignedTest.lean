import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrioLogicStoreFlowAlignedClean

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
A second physical zero-test whose duration is a whole number of pulse periods.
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

namespace Aligned
open Field.Crystal

def route : List Tile := [.b,.a,.a,.a,.b,.a]

private def cert : List Hop :=
  [⟨1,[],digits "2002020001220"⟩,
   ⟨1,[],digits "20212121212"⟩,
   ⟨1,[],digits "1220212212"⟩,
   ⟨0,[],digits "200212200020202021220"⟩,
   ⟨1,[],digits "20021220002020122212121212"⟩,
   ⟨1,[],entry⟩]

theorem start : Panel (Field.register false) entry (assemble route) 96 5 :=
  verify (gs:=cert) (ts:=route) (by decide +kernel)

def boot (s : Tape) := assemble route (reserve 5 s)

theorem launch (hn : 2≤n) (h : Running x n i false) (d : drop x n=boot s) :
    Future (steps x 60) (n+96) ((stack i).reverse++entry) ∧
    drop (steps x 60) (n+96)=s := by
  rw [boot] at d
  obtain ⟨r,t,g⟩ := issue start hn h d
  rw [Nat.add_comm i] at r t
  obtain ⟨q,u⟩ := r.split
  refine ⟨u.future.join ?_,?_⟩
  · rw [List.length_reverse,stack,train_size,←steps_add,show 60+12*i=12*(5+i) by omega]
    exact t.future
  have e : trace (steps x 60) (n+96) 60=stack 5 := q
  rw [Repeat.before,e,g,reserve,Repeat.packed]

def receiver (f : Project.Function) (s : Tape) :=
  assemble clean (Project.select f (reserve 29 s))

def load (f : Project.Function) (s : Tape) :=
  boot (Field.Crystal.plate 46 cell46 prefix48 (receiver f s))

theorem receive (f : Project.Function) (hi : i≤4) (hn : 2≤n)
    (h : Future x n (tail i)) (d : drop x n=receiver f s) :
    Running (steps x 348) (n+534) i (f (code i)) ∧ drop (steps x 348) (n+534)=s := by
  have g := (back hi).follow (Project.write f (code i))
  rw [show 15+i+14=29+i by omega] at g
  have u : Running x (n+534) (29+i) (f (code i)) := by
    obtain ⟨q,m⟩ := g.issue (s:=reserve 29 s) hn ⟨h⟩ d
    exact ⟨q,m⟩
  have t : drop x (n+534)=reserve 29 s := g.after d
  have q : trace (steps x 348) (n+534) 348=stack 29 := u.pulses.split.1
  exact ⟨u.delay,by rw [Repeat.before,q,t,reserve,Repeat.packed]⟩

theorem run (f : Project.Function) (hi : i≤4) (hn : 2≤n)
    (h : Running x n i false) (d : drop x n=load f s) :
    Running (steps x 456) (n+676) i (f (code i)) ∧ drop (steps x 456) (n+676)=s := by
  rw [load] at d
  obtain ⟨p,q⟩ := launch hn h d
  obtain ⟨e,t⟩ := Piece.clock (front hi) (by omega) p q
  have u := receive f hi (by omega) e t
  rw [←steps_add,←steps_add] at u
  exact u

def isZero (p : Bits) : Bool := !p.1 && p.2

theorem matchesZero (hi : i≤4) : isZero (code i)=decide (i=0) := by
  have e : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  rcases e with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem zero (hi : i≤4) (hn : 2≤n) (h : Running x n i false) (d : drop x n=load isZero s) :
    Running (steps x 456) (n+676) i (decide (i=0)) ∧ drop (steps x 456) (n+676)=s := by
  rw [←matchesZero hi]
  exact run isZero hi hn h d

theorem dispatch (o : Op) (a : Bool) (hi : i≤4) (hn : 2≤n)
    (h : Running x n i false) (d : drop x n=load isZero (o.stock a s))
    (ok : o.allowed i (decide (i=0)) a) :
    Running (steps x 4092) (n+5984) (o.update i (decide (i=0)) a)
      (o.next (decide (i=0),a)) ∧ drop (steps x 4092) (n+5984)=s := by
  obtain ⟨p,q⟩ := zero hi hn h d
  have u := o.step (by omega) p q ok
  rw [←steps_add] at u
  exact u

end Aligned

end Flow

end Store

end Logic

end Trio

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
