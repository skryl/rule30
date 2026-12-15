import Rule30.CompassGrowthCounterRaceMachine

/-!
Each DECJZ branch is selected by the actual written cell.
The relation advances one source instruction at a time.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race
open Stop (detector)

variable {x y i : Nat}

def answerY (x y : Nat) (w : Bool) : State :=
  if w then done x else other x (y-1)

def answerX (x y : Nat) (w : Bool) : State :=
  if w then initial (x-1) y else refund y

theorem chooseY (a : i≤x) (b : i≤y) :
    answerY (x-i) (y-i) (outputY (probeY x y i))=Two.step program (initial (x-i) (y-i)) := by
  rw [(yGate a b).1]
  by_cases e : i=y
  · subst i
    simp [answerY,Two.step,initial,program,done]
  rw [afterY (by omega : i<y)]
  simp [answerY,e]

theorem chooseX (a : i≤x) (b : i<y) :
    answerX (x-i) (y-i-1) (outputX (probeX x y i))=Two.step program (other (x-i) (y-i-1)) := by
  rw [(xGate a b).1]
  by_cases e : i=x
  · subst i
    simp [answerX,Two.step,other,program,refund]
  rw [afterX (by omega : i<x)]
  simp [answerX,e,Nat.sub_sub]

def simulation : Two.Realizes program detector where
  Rel := Rel
  finish := by
    intro c z r f
    cases r with
    | growth s z h => exact False.elim (live s f)
    | endAt _ _ h => exact ⟨0,(wins h).1⟩
    | _ => cases f
  advance := by
    intro c z r f
    cases r with
    | endAt _ _ _ => exact False.elim (f rfl)
    | growth s z h =>
      rw [late_step]
      exact ⟨Beacon.lag 0 s,Beacon.progress 0 s,.growth _ _ h.next,fun t _ q => h.quiet ⟨t,q⟩⟩
    | pay x y h =>
      rw [afterRefund h]
      refine ⟨9,by decide,?_,fun t _ g => (armed h).quiet ⟨t,g⟩⟩
      rw [←run_add]
      exact .growth _ _ (entry h)
    | beginAt x y i a b =>
      rw [←chooseY a b,(yGate a b).1]
      refine ⟨26,by decide,?_,?_⟩
      · rw [←run_add]
        by_cases e : i=y
        · subst i
          rw [answerY,decide_eq_true rfl,if_pos rfl]
          exact .endAt _ _ a
        rw [answerY,decide_eq_false e,if_neg (by decide)]
        exact .second _ _ _ a (by omega)
      intro t ht
      rw [←run_add]
      exact safe (by unfold due;omega)
    | second x y i a b =>
      rw [←chooseX a b,(xGate a b).1]
      by_cases e : i=x
      · subst i
        rw [answerX,decide_eq_false (by simp),if_neg (by decide)]
        refine ⟨29,by decide,?_,?_⟩
        · rw [←run_add]
          exact .pay _ _ b
        intro t ht
        rw [←run_add]
        exact safe (by unfold due;omega)
      rw [answerX,decide_eq_true e,if_pos rfl]
      refine ⟨260,by decide,?_,?_⟩
      · rw [←run_add,show 286*i+26+260=286*(i+1) by omega,Nat.sub_sub,Nat.sub_sub]
        exact .beginAt _ _ _ (by omega) (by omega)
      intro t ht
      rw [←run_add]
      exact safe (by unfold due;omega)

theorem starts (x y : Nat) : simulation.Rel (initial x y) (seed x y) :=
  Rel.beginAt x y 0 (Nat.zero_le _) (Nat.zero_le _)

theorem correct (x y : Nat) :
    Halts (Two.step program) (Two.stopped program) (initial x y) ↔
      detector.eventually (seed x y) := simulation.correct (starts x y)

theorem result (x y : Nat) :
    Halts (Two.step program) (Two.stopped program) (initial x y) ↔ y≤x :=
  (correct x y).trans (verdict x y)

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race
