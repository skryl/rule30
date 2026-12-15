import Rule30.CompassGrowthCounterRaceShortenTurn

/-!
A single cell read can steer opposite arithmetic
instructions after arbitrarily many successful X debits.
Both experiments start with exactly the same station.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum.Solo.Shorten

variable {p k : Nat} {z : Row}

def actual (p : Nat) (w : Watch p) (z : Row) (u : Nat) :=
  let r := travel w z u
  (r.wait.val, program p r.pc)

def atEnd (p k : Nat) := date p 2 k (k/13)+11

theorem Trace.operation (a : Trace p k z) (l : 13≤k) (q : width k≠0) :
    actual p (Solo.initial p) z (atEnd p k)=
      (0,program p (adjustPC (borrow k) (width k))) := by
  let t := date p 2 k (k/13)
  have g := a.2.2.2.1 (k/13) (Nat.le_refl _)
  have f := correction p (run z t) l
  unfold width at q
  rw [Chase.fix,if_neg q] at f
  have v := arrival f
  change actual p _ z (t+11)=_
  rw [actual,advanceTime,g]
  dsimp only at v
  rw [v]
  rfl

theorem resume (p : Nat) (z : Row) (t u : Nat) :
    actual p (travel (Solo.initial p) z t) (run z t) u=
      actual p (Solo.initial p) z (t+u) := by
  rw [actual,actual,advanceTime]

def short (j : Nat) := small (13*j)
def long (j r : Nat) := small (13*(j+r)+2)

theorem phaseShort (j : Nat) :
    phase (short j)=phase 6 ∧ phase (short j/13)=phase 9 := by
  constructor <;> apply Fin.ext <;> dsimp [short,small,phase] <;> omega

theorem phaseLong (j r : Nat) :
    phase (long j r)=phase 6 ∧ phase (long j r/13)=phase 5 := by
  constructor <;> apply Fin.ext <;> dsimp [long,small,phase] <;> omega

theorem arithmetic (j r : Nat) :
    width (short j)=7 ∧ borrow (short j)=true ∧ width (long j r)=6 ∧ borrow (long j r)=false := by
  simp only [width,borrow,(phaseShort j).1,(phaseShort j).2,(phaseLong j r).1,(phaseLong j r).2]
  decide +kernel

theorem visits (p j r : Nat) :
    9+143*j=short j/13 ∧ long j r/13=short j/13+22+143*r ∧
    moment p (short j)+1629+22308*j=atEnd p (short j) ∧
    atEnd p (short j)+6292+40898*r=atEnd p (long j r) := by
  unfold atEnd date moment sampleTime refill distance visit short long small
  omega

theorem opposite (p j r : Nat) :
    let k := short j
    let y := long j r
    let t := moment p k
    let w := travel (Solo.initial p) (row p y) t
    let v := run (row p y) t
    let edited := Growth.replace v (location k) (!(v (location k)))
    w.head=scan (distance k) ∧
    actual p w edited (atEnd p k-t)=(0,Two.Instr.decY (adjustPC true 6) .stop) ∧
    actual p w v (atEnd p y-t)=(0,Two.Instr.incY (adjustPC false 5)) := by
  have l : short j<long j r := by unfold short long small;omega
  have b : 13≤short j := by unfold short small;omega
  have g := oneCell p (n:=13*j) l
  have f : Covers p (long j r) (row p (long j r)) := fun _ _ _ => rfl
  have q := f.trace (by omega) (cold _)
  obtain ⟨a,c,d,e⟩ := arithmetic j r
  have m := (visits p j r).2.2
  dsimp only
  refine ⟨g.2.2.1,?_,?_⟩
  · have eq := g.2.2.2
    have u := g.2.1
    have operation := g.1.operation b (show width (short j)≠0 by omega)
    rw [show small (13*j)=short j from rfl] at eq u operation
    rw [←eq,←u,resume,Nat.add_sub_of_le (show moment p (short j)≤atEnd p (short j) by omega),
      operation,a,c]
    rfl
  rw [resume,Nat.add_sub_of_le (by omega),q.operation (by omega) (by omega),d,e]
  rfl

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum.Solo.Shorten
