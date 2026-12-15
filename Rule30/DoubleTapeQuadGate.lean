import Rule30.DoubleTapeQuadWatchProgram

/-!
A repeating table protects the observation interval around an
arbitrary packet device. The only occurrence of the leading table
inside a guard is at the first tick.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad.Gate
open Ruler Routing.Op Watch
set_option Elab.async false

def skip := pre 0 false
def fill : Nat → Row → Row
  | 0,y => y
  | n+1,y => (table skip).make (fill n y)
def start (b : Bool) (n : Nat) (y : Row) := (table (arm b)).make (fill n y)
def width (n : Nat) := 3330*(n+1)
def Begin (n : Nat) (b : Bool) (x : Row) (q : State) :=
  Pins (shift x (-2)) (width n) (start b n Watch.blank) ∧ Mode x q

variable {n i t : Nat} {x y : Row} {q r : State} {b c : Bool}

theorem skip_twice (q : State) : skip (skip q)=q := by decide +revert +kernel
theorem skip_distinct (b : Bool) : skip≠arm b := by
  intro h
  cases b
  · exact absurd (congrFun h 0) (by decide)
  exact absurd (congrFun h 1) (by decide)

theorem pin (n : Nat) (x y : Row) : Pins (fill n x) (3330*n) (fill n y) := by
  induction n with
  | zero => intro _ _ _;omega
  | succ n ih =>
    rw [fill,fill,Nat.mul_succ,Nat.add_comm]
    exact (table skip).preserve ih

theorem beginHere (d : Down x (start b n y)) (v : Mode x q) : Begin n b x q := by
  refine ⟨?_,v⟩
  have e := (table (arm b)).preserve (pin n y Watch.blank)
  rw [table_period,Nat.add_comm,←Nat.mul_succ] at e
  exact fun j lo hi => (d j hi).trans (e j lo hi)

theorem Begin.complete (h : Begin n b x q) :
    ∃ z, Down z (start b n Watch.blank) ∧ Mode z q ∧
      ∀ j : Int, -2-↑(width n) ≤ j → x j=z j := by
  let z := fun j : Int => if j< -2 then start b n Watch.blank (j+2) else x j
  refine ⟨z,?_,h.2.copy (fun _ e => if_neg (by omega)),?_⟩
  · intro i hi
    rw [shift,show z (i+ -2)=start b n Watch.blank (i+ -2+2) from if_pos (by omega),
      show i+ -2+2=i by omega]
  intro i lo
  unfold z
  split
  · have e := h.1 (i+2) (by omega) (by omega)
    rwa [shift,show i+2+ -2=i by omega] at e
  rfl

theorem filled (d : Down x (fill n y)) (v : Mode x q) (l : i<n) :
    ∃ s, Site (run x (3330*i)) skip s := by
  induction i generalizing n x q with
  | zero =>
    cases n with
    | zero => omega
    | succ n => exact ⟨q,Watch.site (f:=skip) (y:=fill n y) d v⟩
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [fill] at d
      obtain ⟨a,e⟩ := transfer (f:=skip) d v
      rw [Nat.mul_succ,Nat.add_comm,run_add]
      exact ih a e (by omega)

theorem Begin.at_slot (a : Begin n b x q) (l : i≤n) :
    ∃ s, Site (run x (3330*i)) (if i=0 then arm b else skip) s := by
  obtain ⟨z,d,v,h⟩ := a.complete
  have slot : ∃ s, Site (run z (3330*i)) (if i=0 then arm b else skip) s := by
    rw [start] at d
    cases i with
    | zero => exact ⟨q,Watch.site d v⟩
    | succ i =>
      obtain ⟨e,g⟩ := transfer d v
      rw [Nat.mul_succ,Nat.add_comm,run_add,if_neg (by omega)]
      exact filled e g (by omega)
  obtain ⟨s,p⟩ := slot
  refine ⟨s,p.copy ?_⟩
  intro j lo
  have u := Ruler.same h (3330*i) (j-↑(3330*i:Nat)) (by unfold width;omega)
  rwa [frame,frame,Int.sub_add_cancel] at u

theorem Begin.first (a : Begin n b x q) : Site x (arm b) q :=
  ⟨(a.at_slot (Nat.zero_le _)).choose_spec.1,a.2⟩

theorem Begin.gap (a : Begin n b x q) (e : Site (run x t) (arm c) r)
    (l : t≤3330*n) : t=0 := by
  let k := t/3330
  by_cases lo : t-3330*k≤1745
  · obtain ⟨s,h⟩ := a.at_slot (by unfold k;omega : k≤n)
    have g : Site (run (run x (3330*k)) (t-3330*k)) (arm c) r := by
      rw [←run_add,show 3330*k+(t-3330*k)=t by unfold k;omega]
      exact e
    have u := h.gap g lo
    by_cases z : k=0
    · omega
    rw [if_neg z] at h
    have v := h.1.unique (g.copy (by rw [u];intro _ _;rfl)).1
    exact (skip_distinct c v).elim
  obtain ⟨s,h⟩ := a.at_slot (by unfold k at *;omega : k+1≤n)
  have g : Site (run (run x t) (3330*(k+1)-t)) (if k+1=0 then arm b else skip) s := by
    rw [←run_add,show t+(3330*(k+1)-t)=3330*(k+1) by unfold k;omega]
    exact h
  have u := e.gap g (by unfold k;omega)
  unfold k at *
  omega

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad.Gate
