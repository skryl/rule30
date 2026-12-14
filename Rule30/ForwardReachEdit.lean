import Rule30.ForwardReachClock

/-!
Separate the ordinary repeated computation from comparison orbits.
An edit at a write can be carried across any number of later epochs.
The selected site controls both second-stage destinations, whereas
the other site controls neither.
-/
namespace Rule30.ForwardReach
open RingScan ForwardWall

def Link.site (l : Link) (q : Bool) := if l.schedule.direct=q then l.d+1 else l.d+2

def separation (r n m : Nat) := epoch r m-epoch r n

def Pair.reverse (p : Pair) : Pair := ⟨!p.left,!p.right⟩

theorem Pair.write (p : Pair) (q : Bool) :
    (p.toggle q).get q=(!p.get q) ∧ (p.toggle q).get (!q)=p.get (!q) := by
  cases q <;> simp [toggle,get]

theorem Pair.opposite (p : Pair) (q : Bool) : p.toggle (!q)=(p.toggle q).reverse := by
  cases q <;> simp [toggle,reverse]

variable {x y : Tape} {r n m i d t : Nat} {l : Link}

theorem Link.index (l : Link) (q : Bool) (x : Tape) :
    (l.input x).get q=x (l.site q) := by
  unfold input site Plan.input Pair.get
  cases q <;> cases l.schedule.direct <;> rfl

theorem Link.sites (l : Link) (q : Bool) :
    l.d<l.site q ∧ l.site q≤l.d+2 ∧ l.site q≠l.site (!q) := by
  unfold site
  cases q <;> cases l.schedule.direct <;> simp

theorem Link.single (l : Link) (q : Bool) (x : Tape) :
    Through (flipSite x (l.site q)) x l.d ∧
    (l.input (flipSite x (l.site q))).get q=(!(l.input x).get q) ∧
    (l.input (flipSite x (l.site q))).get (!q)=(l.input x).get (!q) ∧
    l.output (flipSite x (l.site q))=l.output x := by
  obtain ⟨a,b,c⟩ := l.sites q
  refine ⟨earlier _ a,?_,?_,?_⟩
  · simp [Link.index,flipSite]
  · simp [Link.index,flipSite,Ne.symm c]
  · unfold output Plan.output cells
    simp only [flipSite,if_neg (show l.d+3≠l.site q by omega),
      if_neg (show l.d+4≠l.site q by omega)]

/-- Finite-prefix agreement can also be pulled back through any fixed
number of ticks. Only the forward direction is used during execution. -/
theorem backward (e : Through (steps x t) (steps y t) d) : Through x y d := by
  let k := 2^(d+t+1)
  have h : d+t+1<k := Nat.lt_two_pow_self
  have f := e.time (k-t)
  rw [←steps_add,←steps_add,Nat.add_sub_of_le (by omega)] at f
  intro i b
  have l := cyclic x 0 (d+t+1) i (by omega)
  have r := cyclic y 0 (d+t+1) i (by omega)
  rw [Nat.zero_add,steps] at l r
  exact l.symm.trans ((f i b).trans r)

/-- The first write law holds with arbitrary replacements at the load. -/
theorem Armed.replace (a : Armed x l) (e : Through y (steps x l.load) l.d) :
    l.input (steps y (l.write-l.load))=(l.input y).toggle (l.command x) := by
  have h : Through (passes y l.load) x l.d := by
    apply backward (t:=l.load)
    rw [cancel]
    exact e
  have g := (a.copy h).select
  rw [cancel,show l.write=l.load+(l.write-l.load) by have := l.dates;omega,
    steps_add,cancel,Link.command,h l.tap (by have := a.range;unfold Link.tap;omega)] at g
  exact g

theorem epoch_le (r : Nat) (e : n≤m) : epoch r n≤epoch r m := by
  induction e with
  | refl => exact Nat.le_refl _
  | @step i _ ih =>
    change epoch r n≤epoch r (i+1)
    have := interval r i
    omega

theorem drift (x : Tape) (e : n≤m) (b : d≤radius r n) :
    Through (steps x (separation r n m)) x d := by
  have u := (since (passes x (epoch r n)) r e).short b
  rw [base,base,show epoch r m=epoch r n+separation r n m by
      unfold separation;have := epoch_le r e;omega,steps_add,cancel] at u
  exact u

theorem Live.held (a : Live x r n l) (e : n≤m) (t : Nat) :
    cells (steps x (epoch r m+t)) l.d=cells (steps x (epoch r n+t)) l.d := by
  rw [steps_add,steps_add]
  exact cells_same (((since x r e).short a.fits).time t)

theorem Live.select (a : Live x r n l) :
    l.input (steps x (epoch r n+l.write))=
      (l.input (steps x (epoch r n+l.load))).toggle (l.command (base x r n)) := by
  rw [steps_add,steps_add]
  exact a.armed.select

theorem Live.relay (a : Live x r n l) (e : n≤m) :
    l.output (steps x (epoch r m+l.use))=
      (l.output (steps x (epoch r n+l.write))).toggle
        ((l.input (steps x (epoch r n+l.write))).get (l.command (base x r n))) := by
  have h := (a.later e).armed.use
  unfold base at h
  rw [←steps_add,←steps_add] at h
  rw [h,show l.command (steps x (epoch r m))=l.command (base x r n) from a.command e,
    Link.output,Link.input,a.held e l.write]
  rfl

/-- No restriction on the four data sites or on sites beyond them. -/
theorem Live.transport (a : Live x r n l) (e : n≤m)
    (b : Through y (steps x (epoch r n+l.write)) l.d) :
    cells (steps y (separation r n m)) l.d=cells y l.d ∧
    l.output (steps y (separation r n m+(l.use-l.write)))=
      (l.output y).toggle ((l.input y).get (l.command (base x r n))) := by
  have g := drift y e a.fits
  refine ⟨cells_same g,?_⟩
  rw [steps_add]
  have h : Through (steps y (separation r n m)) (steps (base x r n) l.write) l.d := by
    rw [steps_add] at b
    exact fun i u => (g _ (by omega)).trans (b i u)
  rw [a.armed.relay h,Link.output,Link.input,cells_same g]
  rfl

theorem Live.sensitive (a : Live x r n l) (e : n≤m) :
    let q := l.command (base x r n)
    let row := steps x (epoch r n+l.write)
    let action := fun v => l.output (steps (flipSite row (l.site v))
      (separation r n m+(l.use-l.write)))
    let actual := l.output (steps x (epoch r m+l.use))
    action q=actual.reverse ∧ action (!q)=actual := by
  let q := l.command (base x r n)
  let z := steps x (epoch r n+l.write)
  have s := l.single q z
  have p := l.single (!q) z
  rw [Bool.not_not] at p
  dsimp only
  rw [(a.transport e s.1).2,(a.transport e p.1).2,a.relay e,
    s.2.2.2,p.2.2.2,s.2.1,p.2.2.1,Pair.opposite]
  exact ⟨rfl,rfl⟩

theorem Live.reverse (a : Live x r n l) :
    let y := flipSite (base x r n) l.tap
    l.input (steps y l.load)=l.input (steps x (epoch r n+l.load)) ∧
    l.input (steps y l.write)=(l.input (steps x (epoch r n+l.write))).reverse := by
  dsimp only
  rw [steps_add,steps_add]
  refine ⟨a.armed.same_load,?_⟩
  change l.input (steps _ _)=(l.input (steps (base x r n) l.write)).reverse
  rw [a.armed.reverse,a.armed.select,Pair.opposite]

end Rule30.ForwardReach
