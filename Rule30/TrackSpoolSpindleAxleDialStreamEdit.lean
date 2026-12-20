import Rule30.TrackSpoolSpindleAxleDialStreamRun

/-!
One changed physical write feeds the whole unbounded suffix. All
subsequent cells are read from the unchanged initial row. There is
no reinstallation between records or at their later recurrences.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Stream
open Bank (Entry Boot eval act)
open Ruler (frame)
set_option maxHeartbeats 1650000
set_option maxRecDepth 6500

def altered (x : Row) (T n : Nat) := alter (frame x (epoch T n)) (atRecord T n)
def following (f : Schedule) (b : Bool) (n : Nat) := act (other (f n)) (value f b n)
def alternate (f : Schedule) (b : Bool) (n i : Nat) :=
  eval ((take f i).drop (n+1)) (following f b n)
def Changed (x : Row) (T L : Nat) (f : Schedule) (b : Bool) (n : Nat) :=
  let y := altered x T n
  let z := frame x (epoch T n)
  let j := datum (atRecord T n)
  (∀i,i≠j → y i=z i) ∧ (∀t,Rightmost (frame y t) (frame z t) j) ∧
    (∀k,let t := period L (atRecord T (n+1))*k
        frame z t j=update (f n) (value f b n) ∧ frame y t j=(!update (f n) (value f b n))) ∧
    ∀i,n<i → Visits (frame y (dateAt T i-epoch T n)) (atRecord T i) L
      (f i) (alternate f b n i)

variable {T i n L : Nat} {x y : Row} {j : Int} {f : Schedule} {b : Bool}

theorem pair (x : Row) (T n t : Nat) :
    Rightmost (frame (altered x T n) t) (frame (frame x (epoch T n)) t) (datum (atRecord T n)) := by
  apply Ruler.front
  refine ⟨?_,fun i l => if_neg (by omega)⟩
  simp [altered,alter,HiddenTile.Cascade.set]

theorem saved (h : Boot x T L b) (f : Schedule) (n : Nat) :
    Pulse.Blank (altered (row x T f) T n) L := by
  have p := ordered T 0
  intro i l
  rw [altered,alter,HiddenTile.Cascade.set,if_neg (by
    unfold datum atRecord site place line;omega)]
  exact clear h f _ (by unfold epoch;omega) _ l

theorem after (h : Boot x T L b) (f : Schedule) (l : n<i) :
    Visits (frame (altered (row x T f) T n) (dateAt T i-epoch T n))
      (atRecord T i) L (f i) (alternate f b n i) := by
  let y := plant x T (take f (i+1))
  obtain ⟨r,k⟩ := split f l
  have len : i=n+1+r.length := by
    have v := congrArg List.length k
    rw [sizeTake,List.length_append,sizeTake,List.length_cons] at v
    omega
  have cut : take f (i+1)=take f n++f n::(r++[f i]) := by
    rw [stepTake,k,List.append_assoc,List.cons_append]
  have a := loaded h (take f (i+1))
  rw [cut] at a
  have z := State.prefixRun (p:=take f n) (r:=f n::(r++[f i])) a
  rw [←Ruler.add,sizeTake,←cut] at z
  have s := State.prefixRun (p:=r) (r:=[f i]) z.reread
  have tm : dateAt T i-epoch T n=931+span r.length := by unfold dateAt epoch span;omega
  have sp : line (move (line (register T) n)) r.length=atRecord T i := by
    unfold atRecord line width move;omega
  have rm : (take f i).drop (n+1)=r := by
    rw [k,show n+1=(take f n++[f n]).length by simp [sizeTake],
      show take f n++f n::r=(take f n++[f n])++r by simp,
      List.drop_left]
  rw [←Ruler.add,←Ruler.add,sp,←tm] at s
  have eq : State (frame (altered y T n) (dateAt T i-epoch T n)) (atRecord T i)
      (alternate f b n i) [f i] := by
    rw [alternate,rm]
    exact s
  have v : Agree (altered (row x T f) T n) (altered y T n) (move (atRecord T i)) := by
    have z := covers x T f (i+1)
    rw [next] at z
    intro k d
    unfold altered alter y HiddenTile.Cascade.set
    rw [z.front _ _ d,z.front _ _ (by unfold atRecord line width datum site place move;omega)]
  exact renew eq (v.front _) (Pulse.front (saved h f n) _)

theorem changed (h : Boot x T L b) (f : Schedule) (n : Nat) :
    Changed (row x T f) T L f b n := by
  let z := frame (row x T f) (epoch T n)
  let y := altered (row x T f) T n
  have d : atRecord T (n+1)≤datum (atRecord T n) := by
    rw [next];unfold move datum site place;omega
  have g : Pulse.Blank z L := clear h _ _ (by have := (ordered T 0).1;unfold epoch;omega)
  have v := (first (all h f) n).2.1.2.2
  rw [←Ruler.add] at v
  refine ⟨fun _ o=>if_neg o,pair _ _ _,?_,fun _ p=>after h f p⟩
  intro k
  have c := recover g _ 0 k _ d
  have u := recover (saved h f n) _ 0 k _ d
  rw [Nat.zero_add,Ruler.origin] at c u
  refine ⟨c.trans v,u.trans ?_⟩
  rw [altered,alter,HiddenTile.Cascade.set,if_pos rfl]
  exact congrArg Bool.not v

end Rule30.TrackSpool.Spindle.Axle.Dial.Stream
