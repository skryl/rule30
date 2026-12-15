import Rule30.CompassGrowthCounterRaceReaderCode

/-!
On actual visits the four computed observations can be replaced
by four raw cells. At most two are used on any single transition.
The sparse reader never computes a future row.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Reader
open Stop (detector)

def taps (z : Row) : Pins := ⟨z 13,z 6,z 5,z 4⟩
def sparse (p : Nat) (q : Label p) (z : Row) := route p q (taps z)

theorem fixedSites {p : Nat} (q : Label p) {x y : Row}
    (a : x 4=y 4) (b : x 5=y 5) (c : x 6=y 6) (d : x 13=y 13) :
    sparse p q x=sparse p q y := by
  simp only [sparse,taps,a,b,c,d]

theorem checkSites {p : Nat} (q : Fin (p+1)) {x y : Row} (a : x 6=y 6) (b : x 13=y 13) :
    sparse p (.check q) x=sparse p (.check q) y := by
  simp only [sparse,taps,route,a,b]

theorem mainSites {p : Nat} (q : Label p) (h : ∀ i,q≠.check i) {x y : Row}
    (a : x 4=y 4) (b : x 5=y 5) : sparse p q x=sparse p q y := by
  cases q with
  | check i => exact False.elim (h i rfl)
  | _ => simp only [sparse,taps,route,a,b]

variable {p : Nat} {c : State p} {z : Row}

theorem check_eq {q : Fin (p+1)} (e : z 6=step z 7) :
    sparse p (.check q) z=dispatch p (.check q) z := by
  simp only [sparse,taps,dispatch,sense,route,e]

theorem gate_eq (v : z 6=false) (u : z 7=true) (q : Label p) (h : ∀ i,q≠.check i) :
    sparse p q z=dispatch p q z := by
  have e : zero z=z 5 := by
    change (!localRule (z 5) (z 6) (z 7))=_
    simp [localRule,v,u]
  have w : z 5=true → Feedback.stop z=z 4 := by
    intro l
    change (!localRule (z 4) (z 5) (z 6))=_
    simp [localRule,l]
  cases q with
  | check i => exact False.elim (h i rfl)
  | down r =>
    simp only [sparse,taps,dispatch,sense,route,e]
    by_cases b : z 5=true
    · rw [w b]
    simp [b]
  | _ => simp only [sparse,taps,dispatch,sense,route,e]

theorem small (a : At p c z) : sparse p c.pc z=dispatch p c.pc z := by
  cases a with
  | check x y i l u =>
    apply check_eq
    rw [(compareRead (plan y) l u).2.1,shield _ _ _ (by unfold meet base;omega) (by decide)]
    exact (xTest l u).1
  | @down s m y w a i b =>
    have l := a.roomFor (i:=m+i) (Nat.le_add_right _ _)
    have h := a.ready.pins (Nat.le_trans (by omega) l) (by omega)
    exact gate_eq h.2.2.1 h.2.2.2 _ (by intro j;simp [drain];split <;> simp)
  | @reload s m y w a u i b =>
    have l := a.roomFor (i:=refill m y+13*i) (Nat.le_add_right _ _)
    have h := a.ready.pins (Nat.le_trans (by omega) l) (by unfold lastX;omega)
    exact gate_eq h.2.2.1 h.2.2.2 _ (by intro j;simp [back])
  | _ => rfl

def compact (p : Nat) : Reduction 289 (sparse p) (terminal p) detector where
  Match := (reduction p).Match
  terminal := (reduction p).terminal
  advance := by
    intro q z g h
    obtain ⟨r,d,f,l,u,m,k⟩ := (reduction p).advance g h
    obtain ⟨c,rfl,a⟩ := g
    exact ⟨r,d,(small a).trans f,l,u,m,k⟩

def reads (p : Nat) (z : Row) := Timer.detects (sparse p) (terminal p) (initial p) z

theorem four (p x y : Nat) : reads p ((code p plan).row (Growth.input x y)) ↔
    detector.eventually ((code p plan).row (Growth.input x y)) := by
  apply (compact p).warmup (Nat.le_refl _) (launch p x y)
  intro i l
  rw [encoded _ _ _ _ (planned p y)]
  exact Cascade.safe _ (Nat.zero_le p) (Nat.zero_le x) (by unfold meet base;omega)

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Reader
