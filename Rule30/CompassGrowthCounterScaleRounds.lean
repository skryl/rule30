import Rule30.CompassGrowthCounterScaleRun

/-!
Reach every correction test on one orbit. Their measured outcomes
cannot become periodic, even after discarding an arbitrary prefix.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Scale
open Ruler (frame)
open Stop (odd)

theorem combine (p : Place) (k l : Nat) : visit p (k+l)=visit (visit p k) l := by
  induction k generalizing p with
  | zero => rw [Nat.zero_add];rfl
  | succ k ih => rw [Nat.succ_add];exact ih _

theorem copy (m v : Nat) : visit (.back m v) (v+1)=entry m := by
  induction v with
  | zero => rfl
  | succ v ih =>
    change visit (next (.back m (v+1))) (v+1)=_
    rw [next,if_neg (by omega),Nat.add_sub_cancel]
    exact ih

theorem transfer (m k : Nat) (h : k≤length m) : visit (entry m) k=.out m k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [successor,ih (by omega),next,if_neg (by omega)]

theorem reached (m : Nat) : visit (entry m) (length m)=test m :=
  transfer m _ (Nat.le_refl _)

def span (m : Nat) := 1+(2*grow m+(odd m).toNat+1)+length (grow m)

theorem returned (m : Nat) : visit (test m) (span m)=test (grow m) := by
  have a : visit (test m) 1=returnTo (grow m) (odd m) := by
    change next (test m)=_
    simp [test,next]
  rw [span,combine,combine,a,returnTo,copy,reached]

def series (n : Nat) : Nat → Nat
  | 0 => n
  | j+1 => grow (series n j)

theorem positive {n : Nat} (h : 0<n) (j : Nat) : 0<series n j := by
  induction j with
  | zero => exact h
  | succ j ih => exact Nat.lt_trans ih (larger ih)

theorem increasing {n i j : Nat} (h : 0<n) (e : i<j) :
    series n i<series n j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have u := larger (positive h j)
    rw [series]
    by_cases b : i=j
    · rwa [b]
    exact Nat.lt_trans (ih (by omega)) u

def amount (x y j : Nat) := series (x+y+1) j

def count (x y : Nat) : Nat → Nat
  | 0 => (2*y+1+1)+length (x+y+1)
  | j+1 => count x y j+span (amount x y j)

theorem visits (x y j : Nat) :
    visit (beginAt x y) (count x y j)=test (amount x y j) := by
  induction j with
  | zero => rw [count,combine,beginAt,copy,reached];rfl
  | succ j ih => rw [count,combine,ih,returned];rfl

theorem visits_later (x y j : Nat) : count x y j<count x y (j+1) := by
  rw [count,span];omega

def roundTime (x y j : Nat) := elapsed (beginAt x y) (count x y j)

def outcome (x y j : Nat) :=
  let z := code.row (Growth.input x y)
  let m := amount x y j
  choose (frame z (roundTime x y j)) m

theorem physical (x y j : Nat) :
    let m := amount x y j
    let p := beginAt x y
    let t := roundTime x y j
    let u := frame (code.row (Growth.input x y)) t
    u=row (test m) ∧ read u m=⟨if odd m then .oddX else .evenX,0,3*m/2⟩ ∧
      watch u m=.copy (outcome x y j) ∧ outcome x y j=odd m ∧
      t+lag m<elapsed p (count x y j+1) := by
  have a := scheduled (installed x y).1 (count x y j)
  dsimp only at a
  rw [visits] at a
  have h : 0<amount x y j := positive (Nat.succ_pos _) j
  have v : Valid (test (amount x y j)) := ⟨h,Nat.le_refl _⟩
  obtain ⟨c,_,d,_⟩ := turn h
  have e : frame (code.row (Growth.input x y)) (roundTime x y j)=row (test (amount x y j)) := by
    rw [prepare];exact a.2.2.2
  have b : outcome x y j=odd (amount x y j) := by
    dsimp only [outcome]
    rw [e];exact (decision h).2.2.2.2.2
  dsimp only
  rw [e]
  refine ⟨rfl,?_,by rw [b,c],b,?_⟩
  · exact (readout v).trans (final _)
  change elapsed (beginAt x y) (count x y j)+lag (amount x y j)<_
  rw [←a.2.2.1]
  exact Nat.add_lt_add_left d _

/-- A positive sequence cannot grow by exactly 3/2 forever.
All of its terms would be even. Halving every term would then
give the same recurrence with a strictly smaller first value. -/
theorem no_exact (a : Nat) (d : Nat → Nat) (h : ∀ i, 2*d (i+1)=3*d i)
    (e : d 0=a) : a=0 := by
  induction a using Nat.strongRecOn generalizing d with
  | ind a ih =>
    by_cases b : a=0
    · exact b
    have even (i : Nat) : d i%2=0 := by have := h i;omega
    have f (i : Nat) : 2*(d (i+1)/2)=3*(d i/2) := by
      have := h i
      have := even i
      have := even (i+1)
      omega
    have z := ih (a/2) (by omega) (fun i => d i/2) f (congrArg (·/2) e)
    have := even 0
    omega

theorem aperiodic (x y start period : Nat) (p : 0<period) :
    ¬∀ j≥start, outcome x y (j+period)=outcome x y j := by
  intro h
  let n := x+y+1
  let d (i : Nat) := series n (start+i+period)-series n (start+i)
  have inc (i : Nat) : series n (start+i)<series n (start+i+period) :=
    increasing (Nat.succ_pos _) (by omega)
  have e (i : Nat) : 2*d (i+1)=3*d i := by
    let j := start+i
    have a : odd (series n (j+period))=odd (series n j) := by
      have g := h j (by unfold j;omega)
      rw [(physical x y _).2.2.2.1,(physical x y _).2.2.2.1] at g
      exact g
    have b := rounded (series n j)
    have c := rounded (series n (j+period))
    have u : series n j<series n (j+period) := inc i
    unfold d
    rw [show start+(i+1)+period=j+period+1 by unfold j;omega,
      show start+(i+1)=j+1 by unfold j;omega,series,series]
    have t : series n (j+period)%2=series n j%2 := by
      unfold odd at a
      have g := decide_eq_decide.mp a
      omega
    unfold j at *
    omega
  have b := no_exact _ d e rfl
  have c := inc 0
  unfold d at b
  omega

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Scale
