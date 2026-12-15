import Rule30.DoubleTapeThreeScheduleMove

/-! One stationary detector covers the whole family. The relation
remains valid on silent infinite runs after both flag streams have
stabilized, including those where the registers continue to grow. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Schedule
open Rule30.Two
set_option Elab.async false

variable {d i j x y : Nat} {p : Table d} {q : State}

inductive Rel (p : Table d) : Config (PC d) → Row → Prop
  | atStep (x y : Nat) (q : State) (i : Nat) (past : ∀ j<i, path p x y q j≠2) :
      Rel p (cfg p x y q i) (run (installed p x y q) (3232*i))

def sim (p : Table d) : Realizes (machine p) (bell 2) where
  Rel := Rel p
  finish := by
    intro c z a b
    cases a with
    | atStep x y q i past =>
      have h := done.mp b
      refine ⟨0,?_⟩
      rw [←run_add,Nat.add_zero]
      exact (trace p x y q _).mpr ⟨i,bound past h,rfl,h⟩
  advance := by
    intro c z r live
    cases r with
    | atStep x y q i past =>
      have h := mt done.mpr live
      refine ⟨3232,by decide,?_,?_⟩
      · rw [←run_add,←Nat.mul_succ,advance h]
        apply Rel.atStep
        intro j lt
        by_cases eq : j=i
        · rwa [eq]
        exact past _ (by omega)
      intro t lt f
      rw [←run_add,trace] at f
      obtain ⟨j,_,e,v⟩ := f
      exact h (by rwa [show i=j by omega])

def input (x y : Nat) := List.replicate x false ++ List.replicate y true

theorem counts (x y : Nat) :
    (input x y).count false=x ∧ (input x y).count true=y := by
  simp [input,List.count_replicate]

def code (p : Table d) (q : State) :=
  Finish.encoder (fun w => maps p (w.count false) (w.count true)) (fun _ => q)
    (fun w => limit d (w.count false) (w.count true))

theorem row (p : Table d) (q : State) (x y : Nat) :
    (code p q).row (input x y)=installed p x y q := by
  rw [code,Finish.physical,(counts x y).1,(counts x y).2]
  rfl

theorem initial (p : Table d) (q : State) (x y : Nat) :
    (sim p).Rel ⟨(loc d 0,q),x,y⟩ ((code p q).row (input x y)) := by
  rw [row]
  exact Rel.atStep x y q 0 (by intro j lt;omega)

theorem correct (p : Table d) (q : State) (x y : Nat) :
    Halts (Two.step (machine p)) (stopped (machine p)) ⟨(loc d 0,q),x,y⟩ ↔
      (bell 2).eventually ((code p q).row (input x y)) :=
  (sim p).correct (initial p q x y)

theorem size (p : Table d) (q : State) (x y : Nat) :
    ((code p q).data (input x y)).length=4239+33128*limit d x y := by
  simp only [code,Finish.encoder,Finish.rawEncoder,List.length_ofFn,(counts x y).1,(counts x y).2]
  unfold Finish.rawSize Finish.spanLeft
  omega

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Schedule
