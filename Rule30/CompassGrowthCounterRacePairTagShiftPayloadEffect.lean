import Rule30.CompassGrowthCounterRacePairTagShiftPayloadCut

/-!
A physical edit after the productive command can change the
receiver's report of exactly the generated bit in its group.
Every earlier command report is preserved. The edited burst
need not preserve any subsequent groups.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Payload
namespace Cut

variable {n m j i d t : Nat} {v : Stream} {b : Bool} {r : Nat → Row}

theorem interior (a : room n m) (l : j≤m) :
    slot n m j<Tag.finalGroup n m := by
  unfold slot Tag.finalGroup;unfold room at a;omega

theorem idle (a : room n m) (l : j≤m) (b : Bool) (v : Stream)
    (u : Nat) (p : u+1=11*slot n m j) :
    tick (boardFor n m b v) u=.idle := by
  have h := interior a l
  unfold Tag.finalGroup at h
  rw [clock a v (.inr (by rw [same_gap a];omega)),pulse,if_neg (by omega),if_neg (by omega)]

theorem Aligned.start (a : ready n m b v) (l : j≤m)
    (e : Aligned r (boardFor n m b v) (port n m) (farPort n m) (11*slot n m j)) :
    let T := 11*slot n m j
    (current r (port n m) (farPort n m) T).spare=
      Tag.showX b (wire r (farPort n m) (T+1)) := by
  dsimp only
  have k := interior a.1 l
  have u := pulse_group (i:=0) (b:=b) a.1 v (.inr k) (by decide)
  rw [Nat.add_zero,pulse,if_pos (by omega),tilted,
    decide_eq_true (by rw [slot_time];omega),Bool.and_true] at u
  have f := (inputs n m b v).seal (slot n m j)
  have h := (outputs a).seal (slot n m j)
  have p := a.1.counts
  rw [decide_eq_true (by unfold slot;omega)] at f
  rw [decide_eq_false (by unfold slot;omega)] at h
  have y : wire r (farPort n m) (11*slot n m j)=true := by
    rw [e.east _ (Nat.le_refl _),
      show 11*slot n m j=11*(2*count n m)+22*j by unfold slot;omega,
      (outputs a).during _ (by unfold span;omega) (by unfold used;omega),message,if_pos (by omega)]
  rw [current,e.sync (Nat.le_refl _) (idle a.1 l b v),e.clocks _ (by omega),u,
    reset a (.inr (Nat.le_of_lt k)),entry,f,h,fetch]
  simp [sample,Tag.view,y]

theorem Aligned.shift (a : ready n m b v) (l : j≤m)
    (e : Aligned r (boardFor n m b v) (port n m) (farPort n m) (11*slot n m j))
    (p : i≤5) :
    let T := 11*slot n m j
    (current r (port n m) (farPort n m) (T+i)).spare=
      (Tag.showX b (wire r (farPort n m) (T+1))).drop i := by
  dsimp only
  induction i with
  | zero =>
    rw [Nat.add_zero,List.drop_zero]
    exact e.start a l
  | succ i ih =>
    rw [current,e.clocks _ (by omega),between a.1 v (.inr (interior a.1 l)) (by omega) (by omega),
      ←Nat.add_assoc,memory]
    change (current r _ _ _).spare.tail=_
    rw [ih (by omega)]
    simp

theorem Aligned.report (a : ready n m b v) (l : j≤m)
    (e : Aligned r (boardFor n m b v) (port n m) (farPort n m) (11*slot n m j))
    (p : i≤5) :
    let T := 11*slot n m j
    delivered r (port n m) (farPort n m) (T+i)=
      (Tag.showX b (wire r (farPort n m) (T+1)))[i]? := by
  dsimp only
  rw [delivered,e.shift a l p]
  simp

theorem intact (a : ready n m b v) (l : j≤m) (p : i≤5) :
    read (boardFor n m b v) (port n m) (farPort n m) (11*slot n m j+i)=
      (Tag.showX b (v j))[i]? := by
  rw [group a (.inr (interior a.1 l)) (by omega),slot,Tag.wanted_post a.1,Tag.value,offer,
    if_pos (by omega),show (2*j-0)/2=j by omega]
  rfl

def phase (b : Bool) := if b then 3 else 2

theorem other (b x y : Bool) (i : Nat) (p : i≤5) (h : i≠phase b) :
    (Tag.showX b x)[i]?=(Tag.showX b y)[i]? := by
  rcases show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 by omega with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases b <;> first | rfl | exact absurd rfl h

theorem changed (a : ready n m b v) (l : j≤m) (e : late n m d) :
    let z := boardFor n m b v
    let X := port n m
    let Y := farPort n m
    let r := broken z X j d
    let T := 11*slot n m j
    (∀t<T+6,t≠T+phase b → delivered r X Y t=read z X Y t) ∧
      read z X Y (T+phase b)=some (v j) ∧
      delivered r X Y (T+phase b)=some (!v j) := by
  dsimp only
  have f := aligned_slot a l e
  dsimp only at f
  have h : phase b≤5 := by cases b <;> decide
  refine ⟨?_,?_,?_⟩
  · intro t k p
    by_cases q : t<11*slot n m j
    · exact f.1.past q (idle a.1 l b v)
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt q)
    rw [f.1.report a l (by omega),intact a l (by omega)]
    exact other _ _ _ _ (by omega) (by omega)
  · rw [intact a l h]
    cases b <;> rfl
  rw [f.1.report a l h,(by decide : ∀x y : Bool,x≠y → x=(!y)) _ _ f.2]
  cases b <;> rfl

end Cut

end Payload

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
