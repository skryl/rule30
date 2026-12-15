import Rule30.CompassGrowthCounterRaceDivisionMarker

/-!
A finite countdown for a reader with bounded positive delays.
The reader takes one transition on every ordinary CA tick.
During a wait it ignores the row entirely. At zero it consults
only its current finite label and the supplied row projection.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Reader

structure Timer (Q : Type) (bound : Nat) where
  pc : Q
  wait : Fin (bound+1)

namespace Timer
variable {Q : Type} {bound : Nat}

def atZero (q : Q) : Timer Q bound := ⟨q,⟨0,by omega⟩⟩
def waiting (q : Q) (n : Nat) : Timer Q bound := ⟨q,⟨min n bound,by omega⟩⟩

def tick (f : Q → Row → Q × Nat) (c : Timer Q bound) (z : Row) : Timer Q bound :=
  if c.wait.val=0 then
    let r := f c.pc z
    waiting r.1 (r.2-1)
  else waiting c.pc (c.wait.val-1)

def travel (f : Q → Row → Q × Nat) : Timer Q bound → Row → Nat → Timer Q bound
  | c, _, 0 => c
  | c, z, t+1 => travel f (tick f c z) (step z) t

def signal (done : Q → Prop) (c : Timer Q bound) := c.wait.val=0 ∧ done c.pc
def detects (f : Q → Row → Q × Nat) (done : Q → Prop) (c : Timer Q bound) (z : Row) :=
  ∃ t,signal done (travel f c z t)

variable {f : Q → Row → Q × Nat} {q r : Q} {z : Row} {d k : Nat}

theorem add (c : Timer Q bound) (z : Row) (k t : Nat) :
    travel f c z (k+t)=travel f (travel f c z k) (run z k) t := by
  induction k generalizing c z with
  | zero => rw [Nat.zero_add,travel,run]
  | succ k ih =>
    rw [Nat.succ_add,travel,travel,ih]
    have e : run z (k+1)=run (step z) k := by
      rw [Nat.add_comm,run_add];rfl
    rw [e]

theorem quiet (f : Q → Row → Q × Nat) (q : Q) (z : Row) (h : d≤bound) (l : k≤d) :
    travel f (waiting (bound:=bound) q d) z k=waiting q (d-k) := by
  induction k generalizing d z with
  | zero => rw [travel,Nat.sub_zero]
  | succ k ih =>
    rw [travel,tick]
    simp only [waiting,Nat.min_eq_left h,if_neg (show d≠0 by omega)]
    exact (by rw [show d-(k+1)=d-1-k by omega]
              exact ih _ (by omega) (by omega))

theorem arrive (a : f q z=(r,d)) (l : 0<d) (h : d≤bound) :
    travel f (atZero (bound:=bound) q) z d=atZero r := by
  cases d with
  | zero => omega
  | succ d =>
    rw [travel,tick]
    simp only [atZero,a,if_true,Nat.add_sub_cancel]
    have e := quiet (bound:=bound) f r (step z) (d:=d) (by omega) (Nat.le_refl _)
    rw [Nat.sub_self] at e
    simpa [waiting] using e

theorem busy {done : Q → Prop} (a : f q z=(r,d)) (h : d≤bound) (l : 0<k) (u : k<d) :
    ¬signal done (travel f (atZero (bound:=bound) q) z k) := by
  cases k with
  | zero => omega
  | succ k =>
    rw [travel,tick]
    simp only [atZero,a,if_true]
    rw [quiet _ _ _ (by omega) (by omega),signal,waiting]
    simp only
    omega

theorem delay {done : Q → Prop} (q : Q) (h : d≤bound) :
    detects f done (waiting (bound:=bound) q d) z ↔ detects f done (atZero (bound:=bound) q) (run z d) := by
  have e : travel f (waiting (bound:=bound) q d) z d=atZero q := by
    rw [quiet _ _ _ h (Nat.le_refl _),Nat.sub_self];simp [waiting,atZero]
  constructor
  · rintro ⟨t,g⟩
    by_cases b : t<d
    · rw [quiet _ _ _ h (by omega),signal,waiting] at g
      dsimp only at g
      omega
    rw [show t=d+(t-d) by omega,add,e] at g
    exact ⟨_,g⟩
  rintro ⟨t,g⟩
  exact ⟨d+t,by rw [add,e];exact g⟩

end Timer

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Reader
