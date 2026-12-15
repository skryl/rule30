import Rule30.ForwardPulsePair
import Rule30.ForwardDelayQueue

/-!
At a Queue pulse the touched ray held by the sensor is exactly
the first 1 below the source. If this ray is the rightmost changed
by the interval of the window, the final reading is 0. For any
shallower touch the reading is 1. The sensor has no list of rays.
-/
namespace Rule30.ForwardPulse
open Ruler (frame)
open Rotor.Front.Pair.Compass
open Queue (Panel panel install launch)
open Pulse (Word)
open CTS (Program)
open ForwardDelay (view beat difference)

def anchor (q : Panel) (k : Nat) := rail q.source (q.distance k/2)

theorem deeper {q : Panel} {k l : Nat} (h : k<l) :
    2*(q.distance k/2)<q.distance l := by
  have g := q.geometry k
  have e := q.geometry l
  have a := q.decreasing h
  omega

theorem revert (x : Row) (t u : Nat) (i : Int) :
    view (frame x t) u i=view x (t+u) i := by
  funext k
  rw [view,view,Ruler.add]

variable {q : Panel} {x : Row} {k m t n : Nat}

theorem park (h : q.touch (frame x m) k) (a : 2*n<q.distance k)
    (b : q.distance k/2<t) :
    window t (view x m (rail q.source n))=
      ⟨view x (m+t) (anchor q k),frame x (m+t) (q.tap k)⟩ := by
  obtain ⟨p,c⟩ := (q.blank ..).mp h.1
  obtain ⟨pos,e,_⟩ := q.geometry k
  have g : HeadContact.Stops (frame x m) q.source (q.distance k) := by
    rw [HeadContact.stops_iff p pos,HeadContact.Clear,e]
    exact ⟨c,h.2⟩
  have z := read p g a b
  rw [revert,revert,Nat.add_zero,e,←Ruler.add] at z
  exact z

theorem classify {j : Nat} (g : Rightmost (frame x t) x (q.tap j))
    (h : q.touch (frame x m) k) (a : 2*n<q.distance k) (b : q.distance k/2<t)
    (c : k≤j) :
    window t (view x m (rail q.source n))=
      ⟨view x (m+t) (anchor q k),decide (k<j)⟩ := by
  rw [park h a b]
  have f := ForwardDelay.shifted g m
  rcases Nat.eq_or_lt_of_le c with e|e
  · subst k
    rw [Bool.eq_not_of_ne f.1,h.2,decide_eq_false (Nat.lt_irrefl _)]
    rfl
  rw [f.2 _ (q.decreasing e),h.2,decide_eq_true e]

theorem level (p : Program) (j : Nat) (w : Word) {i v : Nat}
    (e : Queue.body w+1+m=2^i*(2*v+1)) :
    (panel p).touch (frame (install p j w) (m*beat p j)) (j+i) := by
  let q := panel p
  rw [beat,Nat.mul_left_comm]
  change q.touch (q.after (q.stream (launch j w)) (m*2^j)) (j+i)
  rw [q.clock,Queue.formula,Nat.mul_comm m,←Nat.mul_add,e,←Nat.mul_assoc,←Nat.pow_add]
  exact q.tagged ..

theorem bell (p : Program) (j : Nat) (w : Word) {i v : Nat}
    (e : Queue.body w+1+m=2^i*(2*v+1)) (c : i≤3)
    (a : 2*n<(panel p).distance (j+i)) :
    window (8*beat p j)
        (view (install p j w) (m*beat p j) (rail (panel p).source n))=
      ⟨view (install p j w) ((m+8)*beat p j) (anchor (panel p) (j+i)),decide (i<3)⟩ := by
  have d := difference p j (j+3) w
  have b := (panel p).promptly (j+3)
  rw [←beat,ForwardDelay.nextBeat] at b
  rw [ForwardDelay.nextBeat] at d
  have r : (panel p).distance (j+i)/2<8*beat p j := by
    rcases Nat.eq_or_lt_of_le c with g|g
    · rw [g];exact b
    have y := deeper (q:=panel p) (by omega : j+i<j+3)
    omega
  rw [classify d (level p j w e) a r (by omega : j+i≤j+3),Nat.add_mul]
  simp only [Nat.add_lt_add_iff_left]

end Rule30.ForwardPulse
