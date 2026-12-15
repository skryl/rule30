import Rule30.ForwardLoomPairDiagnostic

/-! Both the ordinary register bit and the effect of a one-bit test
are given explicitly at every frame boundary in the parity family. -/
namespace Rule30.ForwardLoom.PairRead
open Rotor.Front.Pair.Compass.Queue.Flare
open Switch (State applyTo build)

def balance (w : Word) : State :=
  if weight w%2=0 then .second else .third

theorem increased (w : Word) : balance (true::w)=other (balance w) := by
  rw [balance,balance,weight,weight,List.count_cons]
  simp only [beq_self_eq_true,ite_true]
  split <;> split <;> first | rfl | omega

theorem saved (w : Word) :
    (prior w).foldl applyTo .second=balance w ∧
    (prior w).foldl applyTo .third=other (balance w) := by
  induction w with
  | nil => exact ⟨rfl,rfl⟩
  | cons b w ih =>
    cases b
    · have a : balance (false::w)=balance w := by simp [balance,weight,List.count_cons]
      rw [a]
      exact ih
    rw [increased,show other (other (balance w))=balance w by cases balance w <;> rfl]
    exact ⟨ih.2,ih.1⟩

theorem signal (u v : Word) :
    run (row (tape (u++v))) (1248*u.length) (sensor u v)=decide (weight u%2=1) := by
  have a : ops (tape (u++v))=build (prior u)++build (after u v) := by
    rw [ops,decompose,build,List.flatMap_append];rfl
  have b : initial (tape (u++v))=.second := by rw [initial,zeroPhase];rfl
  have e : 1248*u.length=78*(build (prior u)).length := by
    rw [Switch.length,prior,length,size];omega
  rw [sensor,encoded,a,b,e,Switch.row]
  have p := Switch.current (build (prior u)) (build (after u v))
    (Switch.packet (Switch.base (build (prior u)++build (after u v))) .second)
  dsimp only at p
  rw [p.2,Switch.effect,(saved u).1,balance]
  split <;> simp <;> omega

theorem witnesses (u v : Word) :
    run (row (tape (u++v))) (1248*u.length) (sensor u v)=decide (weight u%2=1) ∧
    (Prefix.alarm.eventually (row (tape (u++v))) ↔ weight (u++v)%2=1) ∧
    (Prefix.alarm.eventually (edit u v) ↔ weight (u++v)%2=0) := by
  refine ⟨signal u v,alarm _,?_⟩
  rw [diagnostic,parity]
  omega

end Rule30.ForwardLoom.PairRead
