import Rule30.TrackSpoolSpindleAxleDialStream

/-!
Unbounded execution at fixed slope. A single row supplies all stages
and all their returns. Every stage reads an old operand, writes it on
the same ray and delivers the next state to the following instruction.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Stream
open Bank (Entry Boot eval)
open Ruler (frame)
set_option maxHeartbeats 1450000
set_option maxRecDepth 6500

def Stage (x : Row) (j : Int) (e : Entry) (b : Bool) :=
  Bank.raw x j=b ∧ Writes x j b e ∧ Bank.raw (frame x 1752) (move j)=Bank.act e b

def Visits (x : Row) (j : Int) (L : Nat) (e : Entry) (b : Bool) :=
  ∀k,Stage (frame x (period L (move j)*k)) j e b

def Run (x : Row) (T L : Nat) (f : Schedule) (b : Bool) :=
  ∀i,let j := atRecord T i
     x (datum j)=(f i).2 ∧ Visits (frame x (dateAt T i)) j L (f i) (value f b i)

variable {T i L : Nat} {x y : Row} {j : Int} {f : Schedule} {b : Bool}
  {w : List Entry} {e : Entry}

theorem next (T i : Nat) : atRecord T (i+1)=move (atRecord T i) := by
  unfold atRecord line width move
  omega

theorem age (T i : Nat) : dateAt T (i+1)=dateAt T i+1752 := by
  unfold dateAt span;omega

theorem sweep (s : State x j b (e::w)) (a : Agree y x (move j)) : Stage y j e b := by
  refine ⟨?_,a.store (by unfold move datum place site;omega) s.write,?_⟩
  · rw [Bank.raw,a _ (by unfold move;omega)]
    exact s.signal
  rw [Bank.raw,a.front _ _ (by omega)]
  exact s.step.signal

theorem renew (s : State x j b (e::w)) (a : Agree y x (move j))
    (r : Pulse.Blank y ↑L) : Visits y j L e b := by
  intro k
  have c := recover r (move j) 0 k
  rw [Nat.zero_add,Ruler.origin] at c
  exact sweep s (fun i l => (c _ l).trans (a _ l))

theorem state (h : Boot x T L b) (f : Schedule) (i : Nat) :
    State (frame (plant x T (take f (i+1))) (dateAt T i))
      (atRecord T i) (value f b i) [f i] := by
  have v := loaded h (take f (i+1))
  rw [stepTake] at v
  have z := State.prefixRun (p:=take f i) (r:=[f i]) v
  rw [←Ruler.add,sizeTake,←stepTake] at z
  exact z

theorem address (x : Row) (T : Nat) (f : Schedule) (i : Nat) :
    row x T f (datum (atRecord T i))=(f i).2 := by
  have a := covers x T f (i+1)
  rw [next] at a
  rw [a _ (by unfold move datum place site;omega),stepTake]
  have z := literalData (p:=take f i) (e:=f i) (w:=[]) (installed x T _)
  rw [sizeTake] at z
  exact z

theorem clear (h : Boot x T L b) (f : Schedule) (t : Nat) (l : T≤t) :
    Pulse.Blank (frame (row x T f) t) L := by
  intro i e
  rw [(covers x T f 0).front _ _ (by
    have z := (ordered T 0).2.2.2;unfold atRecord line;omega)]
  exact blank h _ t l i e

theorem all (h : Boot x T L b) (f : Schedule) : Run (row x T f) T L f b := by
  intro i
  have v := covers x T f (i+1)
  rw [next] at v
  exact ⟨address x T f i,renew (state h f i) (v.front _)
    (clear h _ _ (by unfold dateAt;have := (ordered T 0).1;omega))⟩

theorem first (h : Run x T L f b) (i : Nat) :
    Stage (frame x (dateAt T i)) (atRecord T i) (f i) (value f b i) := by
  have v := (h i).2 0
  rwa [Nat.mul_zero,Ruler.origin] at v

end Rule30.TrackSpool.Spindle.Axle.Dial.Stream
