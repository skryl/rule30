import Rule30.MotorSearchScan

/-!
Three actual visits, with the same offset and delay for each local
operation. The launch never changes in response to an observation.
The edited comparisons test the role of an individual OR site.
-/
namespace Rule30.Quick.Seven.Library.Steer.Motor.Loop.Search

def Visit (z : Row) (k : Nat) (p : Pair) : Prop :=
  let t := 22*k
  let j := (19:Int)+2*↑k
  run z (t+15) (j+90)=occupied p ∧
  run z (t+29) (j+101)=unequal p ∧
  ((∃ v, run z (t+22)=start (j+2) v) ↔ occupied p=false) ∧
  ((∃ v, run (flipAt true (j+90) (run z (t+15))) 7=start (j+2) v) ↔ occupied p=true)

theorem visit {x k : Nat} {p : Pair} (h : runs x k) (a : Aligned (state x k) p) :
    Visit (start 19 x) k p := by
  have r := (orbit (j:=19) (by decide) h).1
  have u := ports a (19+2*↑k)
  have c := control a (19+2*↑k) false
  rw [natural] at c
  have pass (n : Nat) : run (start 19 x) (22*k+n)=run (start (19+2*↑k) (state x k)) n := by
    rw [run_add,r]
  dsimp only [Visit]
  rw [pass 15,pass 29,pass 22]
  have f := control a (19+2*↑k) true
  unfold experiment at f
  exact ⟨u.1,u.2,c,f⟩

theorem visits (a b c : Pair) (u : Nat) :
    let z := launch a b c u
    Visit z 7 a ∧
    (a=blank → Visit z 44 b) ∧
    (a=blank → b=blank → Visit z 83 c) := by
  exact ⟨visit (at7 a b c u).1 (matching (at7 a b c u).2),
    fun e => by subst a;exact visit (at44 b c u).1 (matching (at44 b c u).2),
    fun e f => by subst a;subst b;exact visit (at83 c u).1 (matching (at83 c u).2)⟩

/-- Every intermediate reset, including the last one, preserves all
six bits and all suffix data in an injective growing register. -/
theorem intact (a b c : Pair) (u k : Nat) (le : k≤length a b c) :
    let x := boot a b c u
    run (launch a b c u) (22*k)=start (19+2*↑k) (state x k) ∧
    reverseSteps k (state x k)=x := by
  have h : runs (boot a b c u) k := fun i hi => (count a b c u).1 i (by omega)
  exact ⟨(orbit (j:=19) (by decide) h).1,recovered _ _⟩

/-- The very next attempt fails to restore the frame. The site-zero
monitor keeps running after this instant. -/
theorem first_failure (a b c : Pair) (u : Nat) :
    let k := length a b c
    ¬∃ v, run (launch a b c u) (22*k+22)=start (19+2*↑k+2) v := by
  dsimp only
  rw [run_add,(intact a b c u _ (Nat.le_refl _)).1,cycle_iff,(count a b c u).2]
  decide

end Rule30.Quick.Seven.Library.Steer.Motor.Loop.Search
