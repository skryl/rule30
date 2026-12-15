import Rule30.CompassQueueFlareGrowthTerminalResult
import Rule30.CompassQueueFlareProbeObserve

/-! An actual Queue launch and physical contact, including a
one-cell intervention which changes eternal silence to a first hit. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Growth.Terminal
open Pulse (Word)
open CTS (next)
open Focus (address)
open Prefix (alarm)
open Focus.Path (elapsed)

variable (u : Word) (b : Bool)

theorem endpoint :
    let a := plan u
    let w := u++[b]
    let c := clock w
    let s := atStep w u.length
    c.State s a.age ∧ c.parse (c.row a.age) (address u) s.tape=true ∧
      c.tap (address u+1)+↑a.ticks=a.tap ∧
      run (code.row w) a.ticks a.tap=c.row a.age (c.tap (address u+1)) ∧
      s.tape=b::Focus.batch program 0 u := by
  let c := clock (u++[b])
  have h : c.E=launch 0 (u++[b]) := rfl
  have e : c.E+(plan u).age=launch (address u) ([b]++Focus.batch program 0 u) :=
    Focus.stamp program u [b]
  dsimp only
  refine ⟨Focus.state program h,?_,?_,?_,?_⟩
  · rw [atStep,Focus.Path.state,Focus.complete]
    exact (c.parsed e ..).mpr ⟨rfl,rfl⟩
  · rw [clock,chosen];exact (plan u).position _
  · rw [clock,chosen,code,ProbePlan.encoded,chosen];exact (plan u).contact _
  rw [atStep,Focus.Path.state,Focus.complete];rfl

theorem moving (w : Word) (i : Nat) (h : Focus.Path.live program w (i+1)) :
    let c := clock w
    let n := elapsed program w i
    let s := atStep w i
    c.State s n ∧ c.parse (c.row n) (3*i) s.tape=true ∧
      ∃ t,0<t ∧ (∀ v,c.RawMove [6,4,0,0] (c.row n) v ↔ v=t) ∧
        n+t=elapsed program w (i+1) ∧ c.State (next s) (n+t) :=
  Focus.Path.move (loaded w) rfl h

theorem timing : Delay.gap (u++[b]).length<(plan u).dataTick ∧
    (plan u).dataTick<(plan u).signal := by
  rw [ProbePlan.dataTick,ProbePlan.signal,List.length_append,List.length_singleton]
  have e : (plan u).extra=Delay.gap (u.length+1) := rfl
  omega

theorem blankPrefix (u : Word) (g : ¬Halts next target.marked (begin (u++[false])))
    (h : u.length%4≠2) :
    let x := code.row (u++[false])
    let a := plan u
    ¬rings x ∧ first (Copy.flip (run x a.ticks) a.tap) (a.signal-a.ticks) := by
  have f : Halts next target.marked (begin (u++[true])) :=
    (Classify.language _).mpr ((last ..).mpr (.inl ⟨rfl,h⟩))
  have d := (result _).1 f
  rw [chosen] at d
  dsimp only
  rw [exchange]
  refine ⟨(result _).2 g,?_,?_⟩
  · rw [←run_add,Nat.add_sub_of_le (by unfold ProbePlan.signal;omega)]
    exact d.1
  intro j l
  rw [←run_add]
  exact d.2 _ (by omega)

theorem zeros (j m n : Nat) : ¬Classify.Seen m j (List.replicate n false) := by
  induction n generalizing j with
  | zero => simp [Classify.Seen]
  | succ n ih => simp [List.replicate_succ,Classify.Seen,ih]

theorem family (n : Nat) :
    let v := List.replicate (4*n+3) false
    let a := plan v
    let x := code.row (v++[false])
    ¬rings x ∧ first (Copy.flip (run x a.ticks) a.tap) (a.signal-a.ticks) := by
  apply blankPrefix
  · rw [Classify.language,Classify.test]
    simp [trailing,zeros]
  rw [List.length_replicate]
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Growth.Terminal
