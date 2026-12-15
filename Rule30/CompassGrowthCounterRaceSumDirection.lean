import Rule30.CompassGrowthCounterRaceSumWrite

/-!
Five credits before each subtracting correction the finite
remainder would give the opposite sign if X were empty. Its
real exit is a transfer. The two erasure experiments select
addition there. On the unmodified orbit the later real X zero
selects subtraction.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum
variable {p s m v : Nat} {r : Option (Fin 13)} {z : Row}

def earlier (v : Nat) := 4+13*v

theorem direction (a : Live p s m (middle v) r z) :
    let y := middle v
    let i := earlier v
    let t := date p m y i
    let u := date p m y (y/13)
    let atVisit := fun w => listen p y i w (edge p+↑t)
    let add : Label p := .tune false (idx 12 5)
    atVisit (run z t)=.upY (phase 6) (phase 4) ∧
    atVisit (erased z p m y i 0)=add ∧
    atVisit (flip (run z t) (6+↑(age i 0)))=add ∧
    listen p y (y/13) (run z u) (edge p+↑u)=.tune true (idx 12 6) ∧
    Return p z m y true 7 := by
  dsimp only
  obtain ⟨h,q,c,w,_⟩ := falling v
  have b : earlier v+0<middle v/13 := by unfold earlier middle;omega
  have g : earlier v≠0 := by unfold earlier;omega
  have e : phase (middle v)=phase 6 := by apply Fin.ext;dsimp [phase,middle];omega
  have f : phase (earlier v)=phase 4 := by apply Fin.ext;dsimp [phase,earlier];omega
  have l : phase (middle v/13)=phase 9 := by apply Fin.ext;dsimp [phase,middle];omega
  have u := returned a h q
  rw [c,w] at u
  refine ⟨?_,?_,?_,?_,u⟩
  · rw [listen,choose,readDebit a.toPass q (by omega) (Int.le_refl _),decide_eq_true (by omega : earlier v<middle v/13),
      if_pos rfl,e,f]
  · rw [listen,choose,erase a.toPass b,if_neg (by decide),decide_eq_false g,
      if_neg (by decide),e,f];rfl
  · rw [listen,choose,single a.toPass b,if_neg (by decide),decide_eq_false g,
      if_neg (by decide),e,f];rfl
  rw [listen,choose,readDebit a.toPass q (Nat.le_refl _) (Int.le_refl _),
    decide_eq_false (by omega),if_neg (by decide),decide_eq_false (by omega),
    if_neg (by decide),e,l];rfl

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum
