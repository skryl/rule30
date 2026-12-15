import Rule30.DoubleRouteAlarmTime

/-!
A disturbance far to the right of the test site does not disturb
the final clock. At the last high pulse the first five pairs reset.
The highest of these ten cells shields them from the disturbance
long enough to enter the terminal clock with the correct first pair.
-/
namespace Rule30.Double.Route.Toffoli.Alarm
open Rotor.Front.Pair.Compass

/-- The whole right exterior beyond site one may be replaced. -/
theorem silent_like {y : Row} {v : Nat} (a : v.testBit 0=true) (b : v.testBit 1=true)
    (west : ∀ i≤1, y i=seed v i) (t : Nat) : ¬detector.fires (run y t) := by
  let q := Watched.pack (List.ofFn fun i : Fin (t+65) => y i.val)
  have e (i : Int) (l : i<↑t+65) : y i=seed q i := by
    by_cases p : i<0
    · obtain ⟨j,rfl⟩ : ∃ j : Nat, i= -1-↑j := ⟨(-1-i).toNat,by omega⟩
      rw [west _ (by omega),seed.west,seed.west]
    obtain ⟨j,rfl⟩ : ∃ j : Nat, i=j := ⟨i.toNat,by omega⟩
    rw [seed.low,show q=Watched.pack (List.ofFn fun i : Fin (t+65) => y i.val) by rfl,
      Watched.pack_bit,List.getElem?_eq_getElem (by simp;omega),List.getElem_ofFn]
    rfl
  have pair (i : Nat) (l : i≤1) : q.testBit i=v.testBit i := by
    rw [← seed.low,← seed.low,← e _ (by omega),west _ (by omega)]
  intro hit
  apply silent_pair ((pair 0 (by decide)).trans a) ((pair 1 (by decide)).trans b) t
  rw [fires] at hit ⊢
  intro i hi
  exact (light_cone (x:=y) (y:=seed q) (t:=t) (i:=↑i)
    (fun j _ hj => e j (by omega))).symm.trans (hit i hi)

private theorem synced {x y : Row} (west : ∀ i≤0, y i=x i)
    (high : ∀ k<45, run x k 0=true) (k : Nat) (l : k≤45) :
    ∀ i≤0, run y k i=run x k i := by
  induction k with
  | zero => exact west
  | succ k ih =>
    intro i hi
    rw [run,run,step,step,ih (by omega) _ (by omega),ih (by omega) _ hi]
    by_cases e : i=0
    · subst i
      rw [high _ (by omega)]
      rfl
    rw [ih (by omega) _ (by omega)]

private theorem restored {x y : Row} (west : ∀ i≤0, y i=x i)
    (high : ∀ k<45, run x k 0=true) :
    ∀ i≤1, run y 55 i=run x 55 i := by
  have pulse (k : Nat) (l : k<45) : run y k 0=true :=
    (synced west high k (by omega) 0 (by decide)).trans (high k l)
  have f (i : Int) (l : i≤10) : run y 45 i=run x 45 i := by
    by_cases p : i≤0
    · exact synced west high _ (by decide) _ p
    let n := (i-1).toNat/2
    have a := Pulse.five_pairs pulse n 45 (by unfold n;omega) (by decide)
    have b := Pulse.five_pairs high n 45 (by unfold n;omega) (by decide)
    rcases show i=2*↑n+1 ∨ i=2*↑n+2 by unfold n;omega with u|u
    · rw [u];exact a.1.trans b.1.symm
    rw [u];exact a.2.trans b.2.symm
  have g (i : Int) (l : i≤10) : run y 46 i=run x 46 i := by
    change step (run y 45) i=step (run x 45) i
    rw [step,step,f _ (by omega),f _ l]
    by_cases a : i=10
    · subst i
      have e : run x 45 10=true :=
        (Pulse.five_pairs high 4 45 (by decide) (by decide)).2
      simp only [localRule,e,Bool.true_or]
    rw [f _ (by omega)]
  intro i hi
  rw [show 55=46+9 by decide,run_add,run_add]
  exact light_cone (fun j _ hj => g j (by omega))

theorem final_pulse {x y : Row} {v : Nat} (west : ∀ i≤0, y i=x i)
    (high : ∀ k<45, run x k 0=true) (terminal : run x 55=seed v)
    (marked : Four.Signed.alarm.fires (seed v)) (t : Nat) :
    ¬detector.fires (run y t) := by
  by_cases p : t<55
  · intro hit
    let k := min t 44
    have a := synced west high k (by unfold k;omega) 0 (by decide)
    rw [high _ (by unfold k;omega),dark hit k (by unfold k;omega) (by unfold k;omega)] at a
    contradiction
  obtain ⟨n,rfl⟩ : ∃ n, t=55+n := ⟨t-55,by omega⟩
  rw [run_add]
  have f := (Four.Signed.alarm.iff _).mp marked
  apply silent_like ((seed.low v 0).symm.trans (f 0 (by decide)))
    ((seed.low v 1).symm.trans (f 1 (by decide)))
  intro i hi
  rw [restored west high i hi,terminal]

end Rule30.Double.Route.Toffoli.Alarm
