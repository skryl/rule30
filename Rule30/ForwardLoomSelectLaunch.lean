import Rule30.ForwardLoomSelectSource

/-! Two generated D tokens pass in a full cycle before the
selected data launch. Every preceding command stays unmarked. -/
namespace Rule30.SparseTag.Select
open Depth (Walk)
open Rotor.Front.Pair.Compass.Queue.Flare
open Focus.Path (state elapsed)
open Rotor.Front.Pair.Compass.Queue (launch)

variable (d : Nat) (xs : Line) (b : Bool)

theorem ready : Walk (CTS.initial program (raw d xs b)) (base d xs)
    (atPhase 0 (stream (line xs b))) := Lift.arrived d (inner xs b) false

theorem prefixDD : Pass 0 lead 0 lead False :=
  (check 0 lead).iff (by decide +kernel)

theorem complete :
    Walk (CTS.initial program (raw d xs b)) (index d xs) (atPhase 0 (payload xs b)) := by
  apply (ready d xs b).compose
  rw [lineEq,stream_append,payload,rest,stream_append,
    show stream (some b::Books.tail xs)=token (some b)++stream (Books.tail xs) from rfl,
    ←List.append_assoc (token _)]
  exact Depth.Walk.sweep prefixDD (token _++stream (Books.tail xs))

theorem generated : state program (raw d xs b) (index d xs)=atPhase 0 (payload xs b) :=
  (complete d xs b).1

theorem path : Couple.Path target (raw d xs b) (index d xs) :=
  fun j h => ⟨(complete d xs b).live (by cases b <;> simp [atPhase,payload,token]) j h,
    (complete d xs b).2 j h⟩

theorem head : (state program (raw d xs b) (index d xs)).tape.head?=some b := by
  rw [generated]
  cases b <;> rfl

theorem before : Couple.Path target (raw d xs b) (index d xs+1) := by
  intro j h
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with a|rfl
  · exact path d xs b _ a
  change ¬CTS.halted (state program (raw d xs b) (index d xs)) ∧
    ¬Mark (state program (raw d xs b) (index d xs))
  constructor
  · rw [generated]
    cases b <;> simp [CTS.halted,atPhase,payload,token]
  rw [generated]
  intro g
  have e := congrArg Fin.val g.1
  exact (by decide : (0:Nat)≠3) e

theorem step : state program (raw d xs b) (index d xs+1)=
    atPhase 1 ((payload xs b).drop 1) := by
  rw [Focus.Path.successor,generated]
  cases b <;> simp only [payload,token,List.cons_append,List.nil_append,List.drop_succ_cons,
    List.drop_zero] <;> simp [CTS.next,atPhase,program,stream,send]

end Rule30.SparseTag.Select
