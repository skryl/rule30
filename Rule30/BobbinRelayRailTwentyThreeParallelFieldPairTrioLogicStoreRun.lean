import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrioLogicStoreSecond
import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrioLogicStorePin
import Rule30.BobbinRelayRailTwentyThreeParallelFieldRead

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Two equal-charge stores followed by two FIFO reads, with the remaining credit and arbitrary continuation preserved.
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

variable {a c : Bool}

def writePair (a b : Bool) (s : Tape) := assemble prepare (block a (block b s))
def release (s : Tape) := assemble first (assemble second s)
def layout (a b : Bool) (s : Tape) := writePair a b (release s)
def setup (a b : Bool) (s : Tape) := layout a b (reserve 169 s)

theorem pairPanel (a b : Bool) :
    Panel (Field.register false) (both a b) (writePair a b) 1088 59 :=
  start.follow ((store a).follow (storeAgain a b))

theorem laterPanel (a b : Bool) :
    Panel (Field.register false) (Field.register b) (layout a b) 2846 169 :=
  (pairPanel a b).follow ((releaseFirst a b).follow (releaseSecond a b))

private theorem takeFuture (e : u.take v.length=v) (h : Future x n u) : Future x n v := by
  induction v generalizing u x with
  | nil => rfl
  | cons q v ih =>
    cases u with
    | nil => simp at e
    | cons p u =>
      simp only [List.length_cons,List.take_succ_cons,List.cons.injEq] at e
      rw [future_cons] at h ⊢
      exact ⟨h.1.trans e.1,ih e.2 h.2⟩

private theorem sooner (g : Panel (Field.register false) u w m k)
    (e : u.take (Field.register c).length=Field.register c)
    (hn : 2≤n) (h : Running x n i false) (d : drop x n=w s) :
    Running x (n+m) (i+k) c := by
  have f : Panel (tag true) (Field.register c) w m k := by
    refine ⟨g.shift,g.tail,g.through,?_⟩
    intro x s n l y t
    have z := g.issue l y t
    exact ⟨z.1,⟨takeFuture e z.2.future⟩⟩
  cases c with
  | false => exact (transmit (q:=true) (p:=true) f hn h d).1
  | true => exact (transmit (q:=true) (p:=false) f hn h d).1

theorem records (hn : 2≤n) (h : Running x n i false) (d : drop x n=layout a b s) :
    Running x (n+1088) (i+59) false ∧
    Running x (n+1638) (i+94) a ∧
    Running x (n+2846) (i+169) b ∧ drop x (n+2846)=s := by
  have q := pairPanel a b
  have t := q.follow (releaseFirst a b)
  have y := laterPanel a b
  refine ⟨sooner q ?_ hn h d,sooner t ?_ hn h d,sooner y ?_ hn h d,y.after d⟩
  · cases a <;> cases b <;> rfl
  · cases a <;> cases b <;> rfl
  exact List.take_length

private theorem direct (f : Running x (n+1) i c) : steps x (12*i+6) n=c := by
  rw [steps_add]
  exact Field.stored f.mark

theorem read (hn : 2≤n) (h : Running x n i false) (d : drop x n=layout a b s) :
    steps x (12*(i+94)+6) (n+1637)=a ∧ steps x (12*(i+169)+6) (n+2845)=b := by
  obtain ⟨_,p,q,_⟩ := records hn h d
  exact ⟨direct p,direct q⟩

theorem resume (hn : 2≤n) (h : Running x n i false) (d : drop x n=setup a b s) :
    Running (steps x 2028) (n+2846) i b ∧ drop (steps x 2028) (n+2846)=s := by
  rw [setup] at d
  obtain ⟨_,_,u,t⟩ := records hn h d
  rw [Nat.add_comm i] at u
  have q : trace (steps x 2028) (n+2846) 2028=stack 169 := u.pulses.split.1
  exact ⟨u.delay,by rw [Repeat.before,q,t,reserve,Repeat.packed]⟩

end Store

end Logic

end Trio

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
