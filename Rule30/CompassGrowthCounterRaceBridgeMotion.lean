import Rule30.CompassGrowthCounterRaceBridgeMachine

/-!
A reader and two pebbles. A pebble can be carried only while
it is at the reader. The reader sees each pebble by coincidence.
All three move by at most one site on each ordinary tick.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Bridge

structure Place where
  reader : Int
  left : Int
  right : Int
  deriving DecidableEq, Repr

inductive Act where
  | stay
  | walk (east : Bool)
  | carry (east : Bool)
  deriving DecidableEq, Repr

def slide (p : Int) (d : Bool) (k : Nat) := if d then p+↑k else p-↑k

def motion (a : Act) (f : Place) : Place :=
  match a with
  | .stay => f
  | .walk d => {f with reader := slide f.reader d 1}
  | .carry true =>
    ⟨f.reader+1,f.left,if f.right=f.reader then f.right+1 else f.right⟩
  | .carry false =>
    ⟨f.reader-1,if f.left=f.reader then f.left-1 else f.left,f.right⟩

def steps (a : Act) (f : Place) : Nat → Place
  | 0 => f
  | k+1 => motion a (steps a f k)

def home (p : Int) : Place := ⟨p,p,p⟩
def aligned (d : Bool) (p : Int) (k : Nat) : Place :=
  let r := slide p d k
  ⟨r,if d then p else r,if d then r else p⟩
def tracked (p : Int) (i : Nat) := aligned true p (286*i)
def writing (p : Int) (i : Nat) := aligned true p (286*i+1)
def leg (d : Bool) (p : Int) (q k : Nat) : Place :=
  {aligned d p (286*q) with reader := slide p d k}
def reading (d : Bool) (p : Int) (q i : Nat) := leg d p q (286*i)
def loading (d : Bool) (p : Int) (q i : Nat) := leg d p q (286*i+1)
def goal (d : Bool) (p : Int) (q : Nat) := slide p d (286*q)
def arrived (f : Place) (d : Bool) := if d then decide (f.reader=f.right) else decide (f.reader=f.left)

theorem speed (a : Act) (f : Place) :
    let g := motion a f
    (f.reader-1≤g.reader ∧ g.reader≤f.reader+1) ∧
      (f.left-1≤g.left ∧ g.left≤f.left+1) ∧ (f.right-1≤g.right ∧ g.right≤f.right+1) := by
  cases a with
  | stay => dsimp [motion];omega
  | walk d => cases d <;> dsimp [motion,slide] <;> omega
  | carry d => cases d <;> dsimp [motion] <;> split <;> omega

theorem local_only (f : Place) (a : Act) :
    (f.reader≠f.left → (motion a f).left=f.left) ∧
    (f.reader≠f.right → (motion a f).right=f.right) := by
  cases a with
  | carry d => cases d <;> simp [motion] <;> omega
  | _ => simp [motion]

theorem add (a : Act) (f : Place) (k u : Nat) :
    steps a f (k+u)=steps a (steps a f k) u := by
  induction u with
  | zero => rfl
  | succ u ih => rw [←Nat.add_assoc,steps,steps,ih]

theorem staying (f : Place) (k : Nat) : steps .stay f k=f := by
  induction k <;> simp_all [steps,motion]

theorem carried (d : Bool) (p : Int) (k u : Nat) :
    steps (.carry d) (aligned d p k) u=aligned d p (k+u) := by
  induction u with
  | zero => rfl
  | succ u ih =>
    rw [steps,ih]
    cases d <;> simp [motion,aligned,slide] <;> omega

theorem walked (d : Bool) (p : Int) (q k u : Nat) :
    steps (.walk d) (leg d p q k) u=leg d p q (k+u) := by
  induction u with
  | zero => rfl
  | succ u ih =>
    rw [steps,ih]
    cases d <;> simp [motion,leg,slide] <;> omega

theorem seen (d : Bool) (p : Int) (q i : Nat) :
    arrived (reading d p q i) d=decide (i=q) := by
  cases d <;> dsimp [arrived,reading,leg,aligned,slide] <;> rw [decide_eq_decide] <;> omega

theorem crossed (d : Bool) (p : Int) (q : Nat) :
    reading d p q q=aligned d p (286*q) := rfl

theorem reverse (d : Bool) (p : Int) (q : Nat) :
    aligned d p (286*q)=reading (!d) (goal d p q) q 0 := by
  cases d <;> dsimp [reading,goal,leg,aligned,slide] <;> congr 1 <;> omega

theorem start (p : Int) : home p=tracked p 0 := by simp [home,tracked,aligned,slide]

theorem site_eq (p : Int) (i : Nat) : (tracked p i).reader=site p i := by
  dsimp [tracked,aligned,slide,site]
  omega

theorem next_site (p : Int) (i : Nat) : (writing p i).reader=site p i+1 := by
  dsimp [writing,aligned,slide,site]
  omega

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Bridge
