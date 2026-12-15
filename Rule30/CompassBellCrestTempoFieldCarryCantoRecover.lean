import Rule30.CompassBellCrestTempoFieldCarryCantoSync

/-! After either single intervention the original launch phases remain exactly recognizable on the same column. There is no missed launch in the transition. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Canto
open Pulse (Word)
open Recur
open Rule30.HiddenTile
open Fir (view)
open Alto (beat origin)


variable {r : Nat → Row} {n t u k p : Nat}

theorem always (h : Alto.Covered r n true) (k : Nat) (e : Bool)
    (l : p<14) (b : Alto.armed (cut r (day n k) e) t p) :
    origin n≤t ∧ p=clock n t := by
  by_cases a : t≤day n k
  · exact (adapt h k e a l).mp b
  have g := rises n k
  refine ⟨by omega,?_⟩
  by_cases q : day n k+17≤t
  · refine alignPhase (by omega) l b (Alto.window-13) (by unfold Alto.window;omega) false ?_
    intro i _
    exact cold h k e (by unfold origin Alto.window at g;unfold Alto.window;omega)
  refine alignPhase (by omega) l b 0 (by unfold Alto.window;omega) true ?_
  intro i d
  have f : 1≤lag e := by cases e <;> decide
  rw [same h k e (by unfold origin Alto.window period at g;unfold Alto.window period;omega),
    stable h (by unfold origin at g;omega)]

theorem afterSettled (h : Alto.Covered r n true) (k : Nat) (e : Bool)
    (l : day n k+Alto.window+4≤t) :
    Alto.armed (cut r (day n k) e) t (clock n t) := by
  refine ⟨false,by omega,?_⟩
  intro i _
  rw [cold h k e (by omega)]
  apply congrArg (beat false)
  have g := rises n k
  unfold origin Alto.window period at g
  unfold clock Alto.phase Alto.window period
  unfold Alto.window period at l
  omega

theorem recover (h : Alto.Covered r n true) (k : Nat) (e : Bool) :
    Timed (cut r (day n k) e) n := by
  apply sufficient (fun _ _ => always h k e)
  intro t l
  by_cases b : day n k+Alto.window+4≤t
  · exact ⟨t,by omega,by omega,afterSettled h _ _ b⟩
  by_cases q : t≤day n k
  · exact ⟨t,by omega,by omega,(adapt h k e q (by unfold clock Alto.phase;omega)).mpr ⟨l,rfl⟩⟩
  refine ⟨day n k,by omega,by omega,?_⟩
  exact (adapt h k e (Nat.le_refl _) (by unfold clock Alto.phase;omega)).mpr ⟨rises n k,rfl⟩

def shot (r : Nat → Row) (t : Nat) := sync r t 12 ∨ sync r t 3 ∨ sync r t 8

theorem Timed.shot (h : Timed r n) (t : Nat) : shot r t ↔ ∃j,t=Alto.stamp n j := by
  rw [Canto.shot,h,h,h]
  constructor
  · let k := (t-origin n)/14
    rintro (⟨a,b⟩|⟨a,b⟩|⟨a,b⟩)
    · exact ⟨3*k,by unfold Alto.stamp k clock Alto.phase origin Alto.window period at *;omega⟩
    · exact ⟨3*k+1,by unfold Alto.stamp k clock Alto.phase origin Alto.window period at *;omega⟩
    exact ⟨3*k+2,by unfold Alto.stamp k clock Alto.phase origin Alto.window period at *;omega⟩
  rintro ⟨j,rfl⟩
  unfold Alto.stamp clock Alto.phase origin Alto.window period
  rcases show j%3=0 ∨ j%3=1 ∨ j%3=2 by omega with e|e|e <;> rw [e] <;> omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Canto
