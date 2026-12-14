import Rule30.Quad.HiddenWrite
import Rule30.WatchHeadReturn

/-!
The computed output selects the first nonblank ray of a recurring
scan. Both branches have unbounded addresses. The input is a finite
patch when the bank is eventually blank to the right. A selected
address can also be initialized by one flip at tick zero.
-/
namespace Rule30.Quad.Hidden
set_option maxRecDepth 4096
open Ruler (frame add)
open HeadContact (Train probe write Stops)

def edge (m : Row) (u : Bool) : Int := if u && m 0 then 0 else 1

theorem edge_ok (m : Row) (u : Bool) :
    Center.Edge (frame (seed m u) 322) (edge m u) := by
  have r := (high m u).release
  by_cases g : (u && m 0)=true
  · rw [edge,if_pos g]
    exact ⟨r.1.trans g,clear m u⟩
  rw [edge,if_neg g]
  refine ⟨r.2.1,?_⟩
  intro j hj
  by_cases z : j=0
  · rw [z,r.1];exact Bool.eq_false_iff.mpr g
  exact clear _ _ _ (by omega)

def machine (m : Row) (u : Bool) : Train where
  seed := frame (seed m u) 322
  site := edge m u
  period := span 0
  active := positive _
  start := edge_ok m u
  ready := by
    intro j hj
    rw [←add]
    have lo : 0≤edge m u := by unfold edge;split <;> decide
    simpa only [Nat.mul_one] using (high m u).periodic 0 322 1 j (by omega)

theorem loaded (m : Row) (u : Bool) : (machine m u).seed=frame (seed m u) 322 := by
  simp only [machine]

theorem interval (m : Row) (u : Bool) : (machine m u).period=span 0 := by
  simp only [machine]

variable {m x : Row} {u : Bool}

theorem ordinary (m : Row) (u : Bool) (n : Nat) :
    (machine m u).phase n=frame (seed m u) (322+span 0*n) := by
  rw [Train.phase,loaded,interval,add]

theorem controls (m : Row) (u : Bool) (n : Nat) :
    let y := (machine m u).phase n
    y 0=(u && m 0) ∧ y 1=true ∧ y 328=m 0 ∧ y 372=u ∧
      ∀ j>372, y j=bank m j := by
  let y := (machine m u).phase n
  have a (j : Int) (hj : 0≤j) : y j=frame (seed m u) 322 j := by
    rw [show y=frame (seed m u) (322+span 0*n) from ordinary m u n]
    exact (high m u).periodic _ _ _ _ (by omega)
  have r := (high m u).release
  refine ⟨(a 0 (by decide)).trans r.1,(a 1 (by decide)).trans r.2.1,
    (a 328 (by decide)).trans r.2.2.1,(a 372 (by decide)).trans r.2.2.2,?_⟩
  intro j hj
  change y j=_
  rw [a _ (by omega),(high m u).returned _ hj,high m u j (by omega),source,if_neg (by omega)]

theorem below (m : Row) (u : Bool) (i : Nat) : (machine m u).ray i<0 := by
  let e := machine m u
  apply Int.lt_of_not_ge
  intro bad
  have lo : 0≤e.ray i := bad
  have q : e.phase (2^i*1) (e.ray i)=true := by rw [e.value];decide
  have b : e.seed (e.ray i)=false := by
    have := (e.bounds i).1
    exact e.start.2 _ (by unfold Train.ray;omega)
  have eq : e.phase (2^i*1) (e.ray i)=e.seed (e.ray i) := by
    rw [show e.phase (2^i*1)=_ from ordinary m u _]
    rw [show e.seed=_ from loaded m u]
    exact (high m u).periodic 0 322 _ _ (by omega)
  rw [eq,b] at q
  contradiction

/-- An arbitrary target bit and arbitrary deeper contents agree with
the scan invariant at release, provided the sites above are left alone. -/
theorem armed {i : Nat} (h : Aligned x m u ((machine m u).ray i)) :
    (machine m u).Armed i (frame x 322) := by
  rw [Train.Armed,loaded];exact fun j hj => h.same _ _ hj

theorem selected {i : Nat} (h : Aligned x m u ((machine m u).ray i)) (n : Nat) :
    let e := machine m u
    let y := frame x (322+e.spacing i*n)
    probe y e.site (e.distance i)=
        ((x (e.ray i) ^^ prepare (e.ray i)) ^^ decide (n%2=1)) ∧
    probe (frame y (e.spacing i)) e.site (e.distance i)=write y e.site (e.distance i) ∧
    write y e.site (e.distance i)=(!probe y e.site (e.distance i)) := by
  dsimp only
  rw [add]
  exact ⟨by rw [(armed h).forever,h.load (below m u i)],((armed h).always n).cycle.2⟩

/-- Every positive launch chooses exactly one stopping address, using
the current contents of the moving storage rays. -/
theorem dispatch (m : Row) (u : Bool) (n : Nat) (pos : 0<n) :
    let e := machine m u
    let y := frame (seed m u) (322+span 0*n)
    ∃ i, Stops y e.site (e.distance i) ∧ ∀ j, Stops y e.site (e.distance j) → j=i := by
  rw [←ordinary]
  exact (machine m u).all_launches n pos

/-- At every visit to i, the interval from its tap to zero is clear
again. The release decision therefore drives the two writes at any
eligible nearer address. This includes the tap itself when its distance
from zero is a positive multiple of four. -/
theorem pulse (m : Row) (u : Bool) (i n t : Nat) (pos : 0<t) (even : t%2=0)
    (reach : (machine m u).ray i≤ -2*↑t) :
    let j : Int := -2*↑t
    let y := (machine m u).phase (2^i*n)
    Outcome y j t (u && m 0) (y j) (y (j-1)) (y (j-2)) := by
  have p := (machine m u).armed i n
  have r := controls m u (2^i*n)
  have g : Gap ((machine m u).phase (2^i*n)) (-2*↑t) := by
    intro k lo hi
    rw [p k (by omega),loaded,clear _ _ _ hi]
  have a := g.operation r.2.1 pos (by omega) even
  rw [r.1] at a
  exact a

theorem unbounded (m : Row) (u : Bool) (k : Nat) :
    (machine m u).ray (k+1)< -↑k := by
  have h := ((machine m u).bounds (k+1)).1
  have a : (machine m u).site≤1 := by change edge m u≤1;unfold edge;split <;> decide
  unfold Train.ray
  omega

end Rule30.Quad.Hidden
