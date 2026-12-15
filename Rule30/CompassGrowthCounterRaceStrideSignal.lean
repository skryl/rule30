import Rule30.CompassGrowthCounterRaceStrideClock

/-!
Compare two samples eleven ticks apart. An edit at a return
first breaks site 8 at once and site 7 exactly at STOP. This
test on the post-zero suffix uses no phase or expected word.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Stride
open Beacon (Marker press Armed)

def disagrees (r : Nat → Row) (i : Int) (t : Nat) := r (t+11) i≠r t i

def edit (z : Row) (k : Nat) (t : Nat) :=
  if t<k then run z t else run (press (run z k) 0) (t-k)

variable {z : Row} {t k : Nat}

private theorem changeTwo (a : Marker z 0) :
    (∀t<2,run (press z 0) t 7=run z t 7) ∧ run (press z 0) 2 7≠run z 2 7 := by
  have s : z 6=true := by
    rw [a.base _ (by decide)]
    decide
  have u : z 7=true := by
    rw [a.base _ (by decide)]
    decide
  have g : z 8=false := a.one
  have b : z 9=false := a.two
  have v : step (press z 0) 6=step z 6 := by
    change localRule (press z 0 5) (press z 0 6) (press z 0 7)=localRule (z 5) (z 6) (z 7)
    simp [press,Growth.replace,show Beacon.edge 0=8 by rfl]
  have h (x : Row) : step x 7=localRule (x 6) (x 7) (x 8) := rfl
  have m (x : Row) : step x 8=localRule (x 7) (x 8) (x 9) := rfl
  have l : step (press z 0) 7=false ∧ step z 7=false ∧
      step (press z 0) 8=false ∧ step z 8=true := by
    simp [h,m,press,Growth.replace,show Beacon.edge 0=8 by rfl,s,u,g,b,localRule]
  constructor
  · intro t e
    rcases show t=0 ∨ t=1 by omega with rfl|rfl
    · simp [run,press,Growth.replace,show Beacon.edge 0=8 by rfl]
    exact l.1.trans l.2.1.symm
  change step (step (press z 0)) 7≠step (step z) 7
  rw [h (step (press z 0)),h (step z),v,l.1,l.2.1,l.2.2.1,l.2.2.2]
  cases step z 6 <;> decide

structure Silence (r : Nat → Row) (fromTick : Nat) : Prop where
  seven : ∀t,fromTick≤t → ¬disagrees r 7 t
  eight : ∀t,fromTick≤t → ¬disagrees r 8 t

structure Break (r : Nat → Row) (fromTick k : Nat) : Prop where
  seven : disagrees r 7 (k+2-11)
  eight : disagrees r 8 (k-11)
  beforeSeven : ∀t,fromTick≤t → t+11<k+2 → ¬disagrees r 7 t
  beforeEight : ∀t,fromTick≤t → t+11<k → ¬disagrees r 8 t

theorem signal (a : Marker (run z k) 0) (s : Silence (run z) t) (l : t+11≤k) :
    Break (edit z k) t k := by
  have r (u : Nat) (h : u<k+2) : edit z k u 7=run z u 7 := by
    unfold edit
    split
    · rfl
    rw [(changeTwo a).1 _ (by omega),←run_add,Nat.add_sub_of_le (by omega)]
  have b : run z (k+2) 7=run z (k+2-11) 7 := by
    have g := s.seven (k+2-11) (by omega)
    unfold disagrees at g
    rw [show k+2-11+11=k+2 by omega] at g
    exact Decidable.byContradiction g
  have c : run z k 8=run z (k-11) 8 := by
    have g := s.eight (k-11) (by omega)
    unfold disagrees at g
    rw [show k-11+11=k by omega] at g
    exact Decidable.byContradiction g
  constructor
  · rw [disagrees,show k+2-11+11=k+2 by omega,r (k+2-11) (by omega),←b,
      edit,if_neg (by omega),Nat.add_sub_cancel_left,run_add]
    exact (changeTwo a).2
  · rw [disagrees,show k-11+11=k by omega,edit,if_neg (by omega),Nat.sub_self,run,
      edit,if_pos (by omega),←c,show run z k 8=false from a.one]
    exact (by decide : true≠false)
  · intro u g h
    rw [disagrees,r _ h,r _ (by omega)]
    exact s.seven _ g
  intro u g h
  rw [disagrees,edit,if_pos h,edit,if_pos (by omega)]
  exact s.eight _ g

variable {x y : Nat}

def listen (x : Nat) := change (3*x)+5

theorem quiet (h : x<y) : Silence (run (March.physical x y)) (listen x) := by
  have a := armed (by omega : 3*x<3*y)
  have u (t : Nat) (l : listen x≤t) :
      run (March.physical x y) (t+11) 7=run (March.physical x y) t 7 ∧
      run (March.physical x y) (t+11) 8=run (March.physical x y) t 8 := by
    unfold listen at l
    have g := repeats (t:=t-change (3*x)) a (by omega)
    rw [←run_add,←run_add,←Nat.add_assoc,Nat.add_sub_of_le (by omega)] at g
    exact g
  exact ⟨fun t l e => e (u _ l).1,fun t l e => e (u _ l).2⟩

theorem march (h : x<y) (j : Nat) :
    let t := March.endpoint x (y-x) j
    let z := Race.code.row (March.input x y)
    Silence (run z) (listen x) ∧ Break (edit z t) (listen x) t := by
  dsimp only
  rw [March.encoded]
  refine ⟨quiet h,signal (March.returned h j).2 (quiet h) ?_⟩
  rw [March.endpoint,March.epoch_eq]
  have g : 0<March.size (y-x) j := by
    rw [March.amount]
    exact Nat.mul_pos (by omega) (Nat.pow_pos (by decide))
  unfold listen change
  omega

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Stride
