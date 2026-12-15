import Rule30.CompassQueueFlareGrowthTerminal

/-! A single physical input to the controller on every tape.
Changing the last bit changes just one cell at the chosen launch.
The controller and the remaining parameters are identical. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Growth.Terminal
open Pulse (Word)
open CTS (next)
open Prefix (alarm)

variable (u : Word) (b : Bool)

theorem installed (w : Word) : code.row w=(clock w).x := ProbePlan.installed pick w

theorem loaded (w : Word) : (clock w).Loaded program := ProbePlan.loaded _ _

theorem response (w : Word) :
    let s := pick w
    let a := s.outcome (decide (run (code.row w) s.ticks s.tap=s.sense))
    (a=.first → first (code.row w) s.signal) ∧ (a≠.first → ¬rings (code.row w)) := by
  rw [code,ProbePlan.encoded]
  exact (pick w).report _

theorem bit : run (code.row (u++[b])) (plan u).ticks (plan u).tap=(plan u).sense ↔ b=true := by
  rw [code,ProbePlan.encoded,chosen]
  have g := (plan u).head (launch 0 (u++[b])) ([b]++Focus.batch program 0 u)
    (Focus.stamp program u [b])
  simpa only [List.cons_append,List.nil_append,List.head?_cons,Option.some.injEq] using g

theorem exchange :
    Copy.flip (run (code.row (u++[false])) (plan u).ticks) (plan u).tap=
      run (code.row (u++[true])) (plan u).ticks := by
  rw [code,ProbePlan.encoded,ProbePlan.encoded,chosen,chosen]
  exact (plan u).exchange u [] rfl

theorem verdict :
    let s := pick (u++[b])
    s.outcome (decide (run (code.row (u++[b])) s.ticks s.tap=s.sense))=.first ↔
      Halts next target.marked (begin (u++[b])) := by
  dsimp only
  have e : decide (run (code.row (u++[b])) (plan u).ticks (plan u).tap=(plan u).sense)=b := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,bit]
  rw [chosen,e,outcome]

theorem blank :
    let s := pick []
    s.outcome (decide (run (code.row []) s.ticks s.tap=s.sense))≠.first := by
  dsimp only
  have h : ¬run (code.row []) (pick []).ticks (pick []).tap=(pick []).sense := by
    rw [code,ProbePlan.encoded,(pick []).head _ [] (by
      change launch 0 []+Focus.duration program [] 1=launch (Focus.address []) []
      rfl)]
    decide
  rw [decide_eq_false h]
  exact fun e => ((Classify.language _).mp ((outcome [] false).mp e)).elim
    (by simp [Classify.Seen]) (by simp [Classify.Seen])

theorem result (w : Word) :
    (Halts next target.marked (begin w) → first (code.row w) (pick w).signal) ∧
    (¬Halts next target.marked (begin w) → ¬rings (code.row w)) := by
  have h := response w
  rcases split w with rfl|⟨v,a,rfl⟩
  · exact ⟨fun ⟨i,g⟩ => False.elim (Queue.silent (p:=target) (c:=begin []) rfl i g),
      fun _ => h.2 blank⟩
  exact ⟨fun a₀ => h.1 ((verdict v a).mpr a₀),fun a₀ => h.2 (mt (verdict v a).mp a₀)⟩

theorem detected (w : Word) :
    Halts next target.marked (begin w) ↔ alarm.eventually (code.row w) := by
  rw [Prefix.hears]
  by_cases e : Halts next target.marked (begin w)
  · exact iff_of_true e ((result w).1 e).rings
  exact iff_of_false e ((result w).2 e)

theorem observer (w : Word) :
    alarm.eventually (code.row w) ↔ ∃ i,(clock w).RawReport [6,4,0,0] 3 i 0 :=
  (detected w).symm.trans ((clock w).rawObserver (p:=target) (loaded w) rfl)

theorem empty : ¬rings (code.row []) := (response []).2 blank

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Growth.Terminal
