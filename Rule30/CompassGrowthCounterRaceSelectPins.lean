import Rule30.CompassGrowthCounterRaceSelectResult

/-!
The X probe follows a fixed, input-independent list of positions.
Its deviation from the reference wall is written one cell to the
right exactly at zero. A separate three-cell Y test inspects the
first possible upper socket at the current pair number.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Select
open Queue.Flare (bit terminal)
open Center (word_bit)

def xSite (i : Nat) := right (scale i)+↑(clock i+1:Nat)
def ySite (i : Nat) := gate i+5
def xOut (i : Nat) (z : Row) :=
  decide (step z (xSite i+1)≠run ether (clock i+2) (xSite i+1))
def yOut (i : Nat) (z : Row) := step z (ySite i)

variable {x y i : Nat} {b : Bool}

theorem xLow (a : i≤x) (g : i<y) {t : Nat} (e : t≤clock i+2) {j : Int} (h : j≤17) :
    run (board x y b) t j=run (Race.lower (scale x)) t j := by
  by_cases r : y≤x
  · exact initialLow r (by unfold clock at *;omega) h
  exact below (.inl (by omega)) (by unfold change scale;unfold clock at e;omega) h

theorem xRead (a : i≤x) (g : i<y) (b : Bool) :
    let z := run (board x y b) (clock i+1)
    let j := xSite i
    (z j≠run ether (clock i+1) j ↔ i=x) ∧
      xOut i z=decide (i=x) ∧
        step (reversed z j) (j+1)= !(step z (j+1)) := by
  have u (t : Nat) (l : t≤clock i+2) :
      run (board x y b) t (right (scale i)+↑t)≠run ether t (right (scale i)+↑t) ↔ i=x := by
    have k : t≤change (scale x) := by unfold change scale;unfold clock at l;omega
    rw [xLow a g l (by unfold right change scale;unfold clock at l;omega)]
    have v := leftFront (scale x) k
    by_cases p : i=x
    · subst i;exact iff_of_true v.1 rfl
    exact iff_of_false (fun f => f (v.2 _ (by unfold right change scale;omega))) p
  let z := run (board x y b) (clock i+1)
  let j := xSite i
  refine ⟨u _ (by omega),?_,?_⟩
  · apply decide_eq_decide.mpr
    have h := u (clock i+2) (Nat.le_refl _)
    rw [show right (scale i)+↑(clock i+2:Nat)=xSite i+1 by unfold xSite;omega] at h
    exact h
  change step (reversed z j) (j+1)= !(step z (j+1))
  rw [step,step,Int.add_sub_cancel,reversed]
  simp [Growth.replace,localRule,show j+1≠j by omega,show j+1+1≠j by omega]

theorem yRead (a : i≤x) (g : i≤y) (b : Bool) :
    let z := run (board x y b) (clock i)
    let j := ySite i
    z (j-1)=true ∧ z j=decide (i=y) ∧ z (j+1)=false := by
  have f (k : Nat) (l : k<7) :
      run (board x y b) (clock i) (gate i+↑k)=
      if i=y then (48:Nat).testBit k else bit (18+↑k) := by
    rw [ahead _ _ _ _ (by unfold right scale change gate Queue.Flare.gate number clock;omega)]
    by_cases e : i=y
    · subst i
      have u := congrArg (fun w : Nat => w.testBit k) (cut y b).1.2
      dsimp only at u
      rw [word_bit _ _ l] at u
      rw [if_pos rfl]
      exact u
    rw [if_neg e,waiting (by unfold clock;omega) (by
      unfold gate Queue.Flare.gate number clock;omega),periodic]
    apply Queue.Flare.same
    unfold gate Queue.Flare.gate number
    omega
  dsimp only
  rw [ySite,show gate i+5-1=gate i+↑(4:Nat) by omega,show gate i+5+1=gate i+↑(6:Nat) by omega,
    show gate i+5=gate i+↑(5:Nat) by omega,f _ (by decide),f _ (by decide),f _ (by decide)]
  by_cases e : i=y
  · rw [if_pos e,if_pos e,if_pos e,decide_eq_true e];decide
  rw [if_neg e,if_neg e,if_neg e,decide_eq_false e]
  decide

theorem yWrite (a : i≤x) (g : i≤y) (b : Bool) :
    let z := run (board x y b) (clock i)
    yOut i z=decide (i≠y) ∧ ∀ v,yOut i (Growth.replace z (ySite i) v)=(!v) := by
  obtain ⟨l,m,r⟩ := yRead a g b
  constructor
  · rw [yOut,step,l,m,r]
    by_cases e : i=y <;> simp [e,localRule]
  intro v
  rw [yOut,step]
  simp [Growth.replace,l,r,localRule,show ySite i-1≠ySite i by omega,show ySite i+1≠ySite i by omega]

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Select
