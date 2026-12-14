import Rule30.CompassRingBoundary

/-!
A moving observer may retain its entire time series and use an arbitrary
decision procedure. If all observations come from rays above one fixed
lower bound, even that observer cannot identify the pilot's marked event.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Ring.Window
open Ruler (frame)
open CTS (initial next)
open HeadPilot (seed live)
open Pulse (Word)

/-- One additional ray can at most double the return period. -/
theorem twice {x : Row} {p : Nat} {a : Int}
    (h : ∀ i ≥ a, frame x p i = x i) :
    ∀ i ≥ a-1, frame x (p+p) i = x i := by
  rw [Ruler.add]
  intro i hi
  by_cases u : a≤i
  · exact (Ruler.same h p i u).trans (h i u)
  by_cases g : frame x p i=x i
  · have v : ∀ j≥i, frame x p j=x j := by
      intro j hj
      by_cases e : j=i
      · subst j;exact g
      exact h j (by omega)
    exact (Ruler.same v p i (by omega)).trans g
  have d : Rightmost (frame x p) x i := ⟨g,fun j l => h j (by omega)⟩
  have b := (Ruler.front d p).1
  cases ha : frame (frame x p) p i <;> cases hb : frame x p i <;>
    cases hc : x i <;> simp_all only [ne_eq,not_true_eq_false,not_false_eq_true]

def period (d : Nat) := 26*2^d

theorem base (d : Nat) : ∀ i≥-(d:Int), frame seed (period d) i=seed i := by
  induction d with
  | zero => simpa [period] using HeadPilot.reset
  | succ d ih =>
    rw [show period (d+1)=period d+period d by
      rw [period,period,Nat.pow_succ,←Nat.mul_assoc];omega]
    intro i hi
    exact twice ih i (by omega)

theorem multiple (d k : Nat) : ∀ i≥-(d:Int), frame seed (period d*k) i=seed i := by
  induction k with
  | zero => simp [Ruler.origin]
  | succ k ih =>
    rw [Nat.mul_succ,Ruler.add]
    exact fun i hi => (Ruler.same ih _ i hi).trans (base d i hi)

/-- The words differ in their final bit. Each extra group of three
zeros leaves the marked instruction at the same phase. -/
def tape (b : Bool) : Nat → Word
  | 0 => [false,false,b]
  | d+1 => false::false::false::tape b d

theorem head (b : Bool) (d : Nat) : (tape b d).head?=some false := by
  cases d <;> rfl

theorem pad (w : Word) :
    Halts next Plan.pilot.marked (initial Plan.pilot.prog (false::false::false::w)) ↔
    Halts next Plan.pilot.marked (initial Plan.pilot.prog w) := by
  have cycle : next (next (next (initial Plan.pilot.prog (false::false::false::w))))=initial Plan.pilot.prog w := by
    simp [initial,next,Plan.pilot]
  constructor
  · rintro ⟨n,h⟩
    match n with
    | 0 => exact absurd h.2 (by change ¬some false=some true;decide)
    | 1 => exact absurd h.2 (by change ¬some false=some true;decide)
    | 2 => exact absurd h.2 (by change ¬some false=some true;decide)
    | n+3 => rw [iterateSource,iterateSource,iterateSource,cycle] at h;exact ⟨n,h⟩
  rintro ⟨n,h⟩
  refine ⟨n+3,?_⟩;rw [iterateSource,iterateSource,iterateSource,cycle];exact h

theorem marked (b : Bool) (d : Nat) :
    Halts next Plan.pilot.marked (initial Plan.pilot.prog (tape b d)) ↔ b=true := by
  induction d with
  | zero =>
    cases b
    · rw [tape,pad]
      exact iff_of_false miss (by decide)
    exact iff_of_true hit rfl
  | succ d ih => rw [tape,pad,ih]

theorem stride (b : Bool) (d : Nat) :
    body (tape b (d+1))=4096*body (tape b d)+3276 := by
  rw [tape,body,body,body,head]
  change 12+16*(12+16*(12+16*body (tape b d)))=_
  omega

theorem gap (d : Nat) :
    32*launch 0 (tape true d)+1 =
      period (12*d+9)+(32*launch 0 (tape false d)+1) := by
  induction d with
  | zero => decide
  | succ d ih =>
    have m : period (12*(d+1)+9) = period (12*d+9)*4096 := by
      rw [show 12*(d+1)+9=12*d+9+12 by omega,period,period,Nat.pow_add,
        ←Nat.mul_assoc]
    simp only [launch,scale,Nat.mul_zero,Nat.pow_zero,Nat.one_mul] at ih ⊢
    rw [stride,stride,m]
    omega

/-- The whole right half-line starting at physical site t−(12d+9)
has identical bits on two equal-length inputs at *every* time. -/
theorem indistinguishable (d t : Nat) (i : Int) (lo : -(↑(12*d+9:Nat):Int)≤i) :
    frame (code.row (tape true d)) t i=frame (code.row (tape false d)) t i := by
  rw [encoded,encoded,row,row,live,live,gap,←Ruler.add,←Ruler.add,Nat.add_assoc,
    Ruler.add seed (period (12*d+9))]
  exact Ruler.same (base (12*d+9)) (32*launch 0 (tape false d)+1+t) i lo

def trace (depth : Nat) (x : Row) : Nat → Nat → Bool :=
  fun t k => run x t ((k:Int)-↑depth+↑t)

theorem sameTrace (depth : Nat) :
    trace depth (code.row (tape true depth)) = trace depth (code.row (tape false depth)) := by
  funext t k
  exact indistinguishable depth t ((k:Int)-↑depth) (by omega)

/-- Even the entire infinite observation history is insufficient. -/
theorem noReader (depth : Nat) (A : (Nat → Nat → Bool) → Prop) :
    ¬(∀ w, Halts next Plan.pilot.marked (initial Plan.pilot.prog w) ↔
      A (trace depth (code.row w))) := by
  intro h
  have m := (h _).mp ((marked true depth).mpr rfl)
  rw [sameTrace] at m
  exact absurd ((marked false depth).mp ((h _).mpr m)) (by decide)

/-- An observer anchored at a site j reads future rows in *absolute*
coordinates. Its field may include arbitrarily many times and sites. -/
def atSite (x : Row) (t : Nat) (j : Int) : Nat → Int → Bool :=
  fun u k => run x (t+u) (j+k)

theorem shift (x : Row) (t : Nat) (j : Int) :
    atSite x t j=atSite (frame x t) 0 (j-↑t) := by
  funext u k
  have h := congrFun (Ruler.add x t u) (j-↑t+k-↑u)
  simp only [frame] at h
  rw [atSite,atSite,Nat.zero_add]
  rwa [show j-↑t+k-↑u+↑(t+u:Nat)=j+k by omega,Int.sub_add_cancel] at h

/-- A space-time pattern searched for at every possible origin cannot
detect the pilot mark on *this* representation. A prescribed absolute
origin is a different problem. -/
theorem noPattern (A : (Nat → Int → Bool) → Prop) :
    ¬(∀ w, Halts next Plan.pilot.marked (initial Plan.pilot.prog w) ↔
      ∃ t j, A (atSite (code.row w) t j)) := by
  intro h
  apply noMovingTest (fun x => ∃ j, A (atSite x 0 j))
  intro w
  rw [h]
  constructor
  · rintro ⟨t,j,a⟩
    rw [shift] at a
    exact ⟨t,j-↑t,a⟩
  rintro ⟨t,j,a⟩
  refine ⟨t,j+↑t,?_⟩
  rwa [shift,Int.add_sub_cancel]

end Rule30.Rotor.Front.Pair.Compass.Ring.Window
