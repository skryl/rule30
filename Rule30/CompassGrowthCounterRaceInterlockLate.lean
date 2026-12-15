import Rule30.CompassGrowthCounterRaceInterlockSim

/-!
Site 3 distinguishes the short report from ordinary later
hot contacts. Adjacent inputs can separate into an immediate
report and an arbitrarily delayed report, or into a report and
a trajectory which remains dark forever.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Interlock
open Stop (detector)

variable {p s m y k : Nat} {r : Option (Fin 13)} {z : Row}

theorem quick (p y : Nat) : run (short p p y) (visit p (2+y)) 3=true := by
  have a := clear (Store.start p (y+1)) (k:=y) (by omega)
  have f := a.trace 14 (by decide) 3 (by decide) (by decide)
  rw [←(put _ _).track 14 (by decide),←run_add,sync,tag] at f
  rw [short_eq];exact f

theorem slow (a : Pass p s m y r z) (h : hit (phase y)=true) :
    run z (visit p (m+y)) 3=false := by
  have f := a.stage.roomFor a.stage.bound
  have b := a.stage.ready
  have g := b.mount (by omega)
  have u := (b.ideal.contact (by omega)).high ((flag a.stage.room.1 y).trans h)
    (j:=3) (by decide) (by decide)
  rw [←Nat.add_sub_of_le (Nat.le_trans (by omega : s≤s+45) f),run_add,
    g.above (by unfold gap finish;omega),u]
  decide +kernel

theorem Live.report (a : Live p s m y r z) (h : FirstHot y k) :
    Queue.Flare.first z (visit p (contact m y k)+20) := by
  induction k generalizing s m y r with
  | zero =>
    rw [contact]
    have f := a.stage.roomFor a.stage.bound
    have hot := a.stage.ready.hot (by omega) ((flag a.stage.room.1 y).trans h)
    rw [show visit p (m+y)+20=s+(visit p (m+y)-s+20) by omega]
    exact Queue.Flare.first.shift hot fun t l b => a.dark t l ((Stop.fires _).mpr b)
  | succ k ih =>
    have b : 0<y := by
      have g : y≠0 := by rintro rfl;exact zero_good h.bad
      omega
    rw [contact]
    exact ih (a.next b h.1) h.2

theorem unbounded (p k : Nat) :
    let hot := 13^(k+1)
    let cold := 2*hot
    let seed := fun y => (encoding p).row (Growth.input p y)
    Queue.Flare.first (seed (hot-1)) (visit p (2+(hot-1))+3) ∧
    Queue.Flare.first (seed hot) (visit p (contact 2 hot (k+1))+20) ∧
    Queue.Flare.first (seed (cold-1)) (visit p (2+(cold-1))+3) ∧
    ¬detector.eventually (seed cold) := by
  have a : carry (13^(k+1)-1) ∧ ¬carry (13^(k+1)) ∧ carry (2*13^(k+1)-1) := by
    have h : 0<13^k := Nat.pow_pos (by decide)
    rw [Nat.pow_succ]
    unfold carry;omega
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · rw [encoded,row,if_pos a.1];exact first _ _
  · rw [encoded,row,if_neg a.2.1]
    exact (initial _ _).report (powers _)
  · rw [encoded,row,if_pos a.2.2];exact first _ _
  rw [behavior]
  simp [double]

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Interlock
