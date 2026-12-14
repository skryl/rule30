import Rule30.SensorWords

/-!
A 19-bit patch with delayed release. A second input differs only at
site 138. Both examples use the same controller and the same alarm.
-/
namespace Rule30.Sensor

def payload (s k : Nat) := List.ofFn (fun i : Fin k => s.testBit i.val)

theorem loaded (a : Bool) (s k : Nat) (h : s<2^k) :
    Packed (seed a (payload s k)) 1 ((s <<< 4) ||| 5) := by
  intro i
  rw [Nat.testBit_or,Nat.testBit_shiftLeft]
  by_cases small : i<4
  · rw [decide_eq_false (by omega : ¬4≤i),Bool.false_and,Bool.false_or,
      seed,if_neg (by omega),if_pos (by omega),show ((1:Int)+↑i-1).toNat=i by omega]
  rw [decide_eq_true (by omega : 4≤i),Bool.true_and,
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 5<2^4 by decide)
      (Nat.pow_le_pow_right (by decide) (by omega : 4≤i))),Bool.or_false,
    show (1:Int)+i=5+↑(i-4:Nat) by omega,input]
  by_cases lt : i-4<k
  · simp [payload,List.getElem?_eq_getElem,lt]
  rw [List.getElem?_eq_none (by simp [payload];omega),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega)))]
  rfl

def stop (s : Nat) : Nat → Bool
  | 0 => test (s%128)
  | t+1 => (!test (s%128)) && stop (update true s) t

private theorem specification {x : Row} {b : Bool} {s n : Nat} (h : Ready x true b)
    (p : Packed x 1 s) (e : stop s n=true) :
    ∀ m : Nat, reading x m=true ↔ n≤m := by
  induction n generalizing x b s with
  | zero =>
    intro m
    have z : reading x 0=true := (h.evaluate p 0).trans e
    exact iff_of_true (h.latched z (by omega)) (Nat.zero_le _)
  | succ n ih =>
    rw [stop,Bool.and_eq_true] at e
    intro m
    cases m
    · have z : (!reading x 0)=true := by rw [h.evaluate p 0];exact e.1
      have neq : reading x 0≠true := by intro u;rw [u] at z;contradiction
      exact iff_of_false neq (by omega)
    rename_i m
    have q := ih h.next ((h.prepend p).play 373) e.2 m
    rw [reading,epoch,←run_add,show 373+373*m=373*(m+1) by omega] at q
    exact q.trans (by omega)

theorem releases {x : Row} {b : Bool} {s n : Nat} (h : Ready x true b)
    (p : Packed x 1 s) (e : stop s n=true) (t : Nat) :
    (alarm true).fires (run x t) ↔ ∃ m, t=373*m+6 ∧ n≤m := by
  rw [h.reports]
  exact exists_congr (fun m => and_congr_right (fun _ => specification h p e m))

def delayedSeed := seed true (payload 283666 19)
def changedSeed := seed true (payload (283666 ||| (1 <<< 133)) 134)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem certificate : stop ((283666 <<< 4) ||| 5) 14=true := by rfl

set_option maxRecDepth 10000 in
private theorem alternate : stop (((283666 ||| (1 <<< 133)) <<< 4) ||| 5) 1=true := by rfl

theorem reports (t : Nat) :
    (alarm true).fires (run delayedSeed t) ↔ ∃ m, t=373*m+6 ∧ 14≤m :=
  releases (prepared _ _) (loaded true 283666 19 (by decide)) certificate t

theorem changed (t : Nat) :
    (alarm true).fires (run changedSeed t) ↔ ∃ m, t=373*m+6 ∧ 1≤m :=
  releases (prepared _ _) (loaded true _ 134 (by decide +kernel)) alternate t

theorem isolated (i : Int) :
    (delayedSeed i≠changedSeed i) ↔ i=138 := by
  by_cases left : i≤0
  · rw [delayedSeed,changedSeed,seed,seed,if_pos left,if_pos left]
    simp;omega
  let j := (i-1).toNat
  have a : (1:Int)+j=i := by unfold j;omega
  have e := loaded true 283666 19 (by decide) j
  have f := loaded true (283666 ||| (1 <<< 133)) 134 (by decide +kernel) j
  rw [a] at e f
  unfold delayedSeed changedSeed
  rw [e,f]
  by_cases mark : j=137
  · rw [mark]
    exact iff_of_true (by decide +kernel) (by omega)
  have small : (i=138) = False := propext (iff_of_false (by omega) (fun h => h))
  rw [small]
  simp only [Nat.testBit_or,Nat.testBit_shiftLeft]
  by_cases low : j-4<133
  · rw [decide_eq_false (by omega : ¬133≤j-4)]
    simp
  have bit : (1:Nat).testBit (j-4-133)=false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 1<2^1 by decide)
      (Nat.pow_le_pow_right (by decide) (by omega)))
  simp [bit]

end Rule30.Sensor
