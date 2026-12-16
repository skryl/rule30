import Rule30.CompassGrowthCounterRacePairTagShiftPayloadReader

/-!
At every turn sufficiently far along the same characteristic,
one single-cell interruption changes the selected arrival.
The first two sites and every earlier sample at the far site
agree through the windows needed to interpret that arrival.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Payload
namespace Cut

def wire (r : Nat → Row) (X : Int) : Stream := fun t => r t X
def tap (r : Nat → Row) (t : Nat) := Column.direct false (Column.nine (Column.column r) t)

def broken (z : Row) (X : Int) (j d : Nat) :=
  Guard.splice (run z) (22*j+1+d) (flip (run z (22*j+1+d)) (X+↑d))

def slot (n m j : Nat) := 2*count n m+2*j
def late (n m d : Nat) := gap n m+16≤2*d ∧ d≤gap n m

structure Aligned (r : Nat → Row) (z : Row) (X Y : Int) (T : Nat) : Prop where
  clocks : ∀t≤T+5,tap r t=tick z t
  west : ∀t≤T+1,wire r X t=lane z X t
  east : ∀t≤T,wire r Y t=lane z Y t

variable {n m j i g d t : Nat} {v : Stream} {b : Bool}
  {z : Row} {X Y : Int} {r : Nat → Row}

theorem slot_time (n m j : Nat) : 11*slot n m j=gap n m+22*j := by
  unfold slot gap;omega

theorem left_safe (e : late n m d) (z : Row) (X q : Int) (h : q≤X)
    (l : t≤11*slot n m j+13) :
    broken z X j d t q=run z t q := by
  rw [broken,Guard.splice]
  split
  · rfl
  rename_i g
  have p : t=22*j+1+d+(t-(22*j+1+d)) := by omega
  conv => rhs; rw [p,run_add]
  apply light_cone
  intro k _ u
  rw [slot_time] at l
  unfold late at e
  rw [flip,Growth.replace,if_neg (by omega)]

theorem aligned_slot (a : ready n m b v) (l : j≤m) (e : late n m d) :
    let z := boardFor n m b v
    let X := port n m
    let Y := farPort n m
    let g := slot n m j
    let r := broken z X j d
    Aligned r z X Y (11*g) ∧ wire r Y (11*g+1)≠v j := by
  dsimp only
  have f := interrupt a l e.2
  dsimp only at f
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro t h
    rw [tap,tick]
    apply congrArg (Column.direct false)
    apply Column.nine_equal
    intro i u
    exact left_safe e _ _ _ (by unfold port;omega) (by omega)
  · intro t h
    exact left_safe e _ _ _ (Int.le_refl _) (by omega)
  · intro t h
    rw [wire,broken,Guard.splice,lane]
    split
    · rfl
    rw [slot_time] at h
    rw [f.1 _ (by omega),Nat.add_sub_cancel' (by omega)]
  rw [wire,broken,Guard.splice,slot_time,if_neg (by have := e.2;omega),
    show gap n m+22*j+1-(22*j+1+d)=gap n m-d by omega]
  exact f.2

def memory (r : Nat → Row) (X Y : Int) : Nat → Reader
  | 0 => ⟨false,false,[]⟩
  | t+1 => (fetch (memory r X Y t) (wire r X) (wire r Y) t (tap r t)).pop

def current (r : Nat → Row) (X Y : Int) (t : Nat) :=
  fetch (memory r X Y t) (wire r X) (wire r Y) t (tap r t)

def delivered (r : Nat → Row) (X Y : Int) (t : Nat) := (current r X Y t).spare.head?

theorem untouched (z : Row) (X Y : Int) (t : Nat) :
    memory (run z) X Y t=buffer z X Y t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [memory,buffer,ih];rfl

theorem plain (z : Row) (X Y : Int) (t : Nat) :
    delivered (run z) X Y t=read z X Y t := by
  rw [delivered,current,untouched];rfl

theorem Aligned.same (a : Aligned r z X Y (11*g)) (l : t<11*g)
    (h : t+1=11*g → tick z t=.idle) (s : Reader) :
    fetch s (wire r X) (wire r Y) t (tap r t)=
      fetch s (lane z X) (lane z Y) t (tick z t) := by
  rw [a.clocks _ (by omega)]
  by_cases e : t+1=11*g
  · rw [h e];rfl
  cases tick z t <;> try rfl
  simp only [fetch,sample,a.west t (by omega),a.east t (by omega),
    a.west (t+1) (by omega),a.east (t+1) (by omega),a.west (t+2) (by omega),a.east (t+2) (by omega)]

theorem Aligned.sync (a : Aligned r z X Y (11*g)) (l : t≤11*g)
    (h : ∀u,u+1=11*g → tick z u=.idle) :
    memory r X Y t=buffer z X Y t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [memory,buffer,ih (by omega),a.same (by omega) (h t)]

theorem Aligned.past (a : Aligned r z X Y (11*g)) (l : t<11*g)
    (h : ∀u,u+1=11*g → tick z u=.idle) :
    delivered r X Y t=read z X Y t := by
  rw [delivered,current,read,a.sync (by omega) h,a.same l (h t)]

end Cut

end Payload

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
