import Rule30.DoubleRelayBobbinTrackPostRail

/-! Every replayed western front has an exact intervening blank
interval. Its nearest western high is the first changing ray at
the dyadic order of the delay. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Rail
open Rotor.Front.Pair.Compass
set_option Elab.async false

def clock (q : Queue.Panel) (u : Nat) := q.P*u+1
def span (q : Queue.Panel) (r : Nat) := q.P*2^r
def firstAt (q : Queue.Panel) (u : Nat) := q.e.site-2*↑(clock q u)
def travel (q : Queue.Panel) (u r m : Nat) := clock q u+span q r*(2*m+1)
def front (q : Queue.Panel) (u r m : Nat) := firstAt q u+↑(travel q u r m)

variable (q : Queue.Panel) {u r : Nat}

theorem radius (r : Nat) : q.e.site-q.tap r<2*↑(span q r) := by
  have f := (q.e.bounds (q.i+r)).2
  change q.e.distance (q.i+r)<2*(q.e.period*2^(q.i+r)) at f
  rw [Nat.pow_add,←Nat.mul_assoc q.e.period] at f
  change q.e.site-(q.e.site-↑(q.e.distance (q.i+r)))<2*↑(q.e.period*2^q.i*2^r:Nat)
  omega

theorem atTime (u r m : Nat) : travel q u r m=clock q (u+2^r*(2*m+1)) := by
  rw [travel,clock,clock,span,Nat.mul_add q.P,Nat.mul_assoc q.P]
  omega

theorem voltage (u : Nat) (i : Int) :
    q.stream u i=run q.e.seed (clock q u) (i+↑(clock q u)) := by
  rw [q.fromSeed,Ruler.frame]
  rfl

theorem low (j : Int) (a : j<firstAt q u) : q.stream u j=false := by
  rw [voltage]
  exact (q.e.start.after _).2 _ (by unfold firstAt at a;omega)

theorem barrier (a : q.tap r<firstAt q u) (m : Nat) :
    run q.e.seed (travel q u r m) (q.tap r+↑(travel q u r m))=true ∧
    (∀j,q.tap r+↑(travel q u r m)<j → j<front q u r m →
      run q.e.seed (travel q u r m) j=false) := by
  rw [front,atTime,←voltage,q.stride,low q _ a]
  refine ⟨by rw [decide_eq_true (by omega)];rfl,?_⟩
  intro j l b
  let i := j-↑(clock q (u+2^r*(2*m+1)))
  have e : q.stream (u+2^r*(2*m+1)) i=false := by
    rw [q.periodic _ _ _ _ (by unfold i;omega)]
    exact low q i (by unfold i;omega)
  rwa [voltage,show i+↑(clock q (u+2^r*(2*m+1)))=j by unfold i;omega] at e

theorem face (a : q.tap r<firstAt q u) (m : Nat) :
    run q.e.seed (travel q u r m) (front q u r m)=true := by
  rw [front,atTime,←voltage,q.periodic _ _ _ _ a,voltage,
    show firstAt q u+↑(clock q u)=q.e.site-↑(clock q u) by unfold firstAt;omega]
  exact (q.e.start.after _).1

theorem corridor (a : q.tap r<firstAt q u) (m d : Nat) :
    Clear (run q.e.seed (travel q u r m)) (front q u r m) d ↔
      2*↑(clock q u+d:Nat)<q.e.site-q.tap r := by
  have e := barrier q a m
  constructor
  · intro g
    by_cases v : 2*↑(clock q u+d:Nat)<q.e.site-q.tap r
    · exact v
    have h := g (q.tap r+↑(travel q u r m)) (by unfold front firstAt;omega)
      (by unfold front;omega)
    rw [e.1] at h
    contradiction
  exact fun h j l s => e.2 j (by unfold front firstAt at l;omega) s

theorem limit (a : q.tap r<firstAt q u) (m d : Nat)
    (z : Clear (run q.e.seed (travel q u r m)) (front q u r m) d) :
    q.e.site+↑(span q r*(2*m):Nat)<front q u r m-↑d := by
  have y := (corridor q a m d).mp z
  have f := radius q r
  rw [front,firstAt,travel,Nat.mul_add,Nat.mul_one]
  omega

end Rule30.DoubleRelay.Bobbin.Track.Post.Rail
