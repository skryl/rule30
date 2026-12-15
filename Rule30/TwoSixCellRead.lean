import Rule30.TwoSixCellWord

/-!
A fixed decoder reads the physical row at tick 8. It needs the
label count and old width to know the frame size. It does not use
the old label, any instruction, operand bits or test answers.
-/
namespace Rule30.Two.Six.Cell
open Ray (Label Table)
variable {m : Nat}

def digitAt (x : Row) (m i : Nat) :=
  let base := m+2+3*i
  (read x (base+0)).toNat+2*(read x (base+1)).toNat+4*(read x (base+2)).toNat

def decode (x : Row) (m n : Nat) : Finite.Record (Label m) :=
  (Ray.ROM.takeLabel (fun i => read x (i+1)) m,
   List.ofFn fun i : Fin (n+1) => digitAt x m i.val)

namespace Job
variable {j : Job m} {x : Row} {s : Bool}

theorem View.value (h : j.View x s) (v : Allowed j.xs) (g : allowed j.mode s)
    (i : Nat) (l : i≤j.xs.length) :
    digitAt x m i=data (sweep (active j.mode s) 0 j.xs) i := by
  have b (u : Fin 3) := h.digit v g i l u
  have a := safe (active j.mode s) v i
  rw [Six.output] at a
  have e : ∀ d : Fin 6,
      (d.val.testBit 0).toNat+2*(d.val.testBit 1).toNat+4*(d.val.testBit 2).toNat=d.val := by
    decide +kernel
  rw [Six.output,digitAt]
  rw [b ⟨0,by decide⟩,b ⟨1,by decide⟩,b ⟨2,by decide⟩]
  exact e ⟨_,a⟩

theorem View.record (h : j.View x s) (v : Allowed j.xs) (g : allowed j.mode s) :
    decode x m j.xs.length=(j.label s,sweep (active j.mode s) 0 j.xs) := by
  refine Prod.ext (Ray.ROM.take_eq _ (fun i l => h.pc i (by omega))) ?_
  simp only [decode]
  apply List.ext_getElem
  · simp [length]
  intro i l b
  simp only [List.getElem_ofFn]
  rw [h.value v g i (by rw [length] at b;omega)]
  simp [data,b]

variable (j)

theorem ordinary : allowed j.mode j.answer := by
  intro a
  rw [answer,a]
  rfl

theorem selected_record (v : Allowed j.xs) :
    decode (run j.seed 8) m j.xs.length=Finite.step j.p (j.q,j.xs) := by
  have e := chosen_mode j.q (j.p j.q) j.low (v 0)
  change (j.label j.answer,active j.mode j.answer)=select j.q (data j.xs 0) (j.p j.q) at e
  rw [j.physical.record v j.ordinary]
  simp only [Finite.step,← e]

theorem stop (v : Allowed j.xs) :
    run j.seed 8 8=true ↔ Finite.stopped j.p (Finite.step j.p (j.q,j.xs)) := by
  rw [← j.selected_record v,j.physical.record v j.ordinary,j.physical.halt]
  change Ray.done (j.p (j.label j.answer))=true ↔ j.p (j.label j.answer)=.halt
  cases j.p (j.label j.answer) <;> simp [Ray.done]

theorem counterfactual (v : Allowed j.xs) (test : j.mode=.half ∨ j.mode=.third) (b : Bool) :
    let x := run (switch (run j.seed 1) j.count (fun _ => b)) 7
    decode x m j.xs.length=(j.label b,sweep (active j.mode b) 0 j.xs) ∧ x 8=j.alarm b := by
  have a : allowed j.mode b := by intro h;rcases test with e|e <;> rw [e] at h <;> contradiction
  exact ⟨(j.replace b).record v a,(j.replace b).halt⟩

end Job

def cycle (p : Table m) (z : Finite.Record (Label m)) :=
  decode (run (Job.seed ⟨p,z.1,z.2⟩) 8) m z.2.length

theorem exact (p : Table m) (z : Finite.Record (Label m)) (v : Allowed z.2) :
    cycle p z=Finite.step p z :=
  Job.selected_record ⟨p,z.1,z.2⟩ v

theorem rounds (p : Table m) (z : Finite.Record (Label m)) (h : Allowed z.2) (k : Nat) :
    iterateSource (cycle p) z k=iterateSource (Finite.step p) z k := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    rw [iterateSource,iterateSource,exact p z h,ih]
    exact safe _ h

theorem equivalent (p : Table m) (c : Ray.State m) :
    Halts (Two.step p) (Two.stopped p) c ↔
    Halts (cycle p) (Finite.stopped p) (Finite.initial c) := by
  rw [Finite.equivalent]
  apply exists_congr
  intro k
  rw [rounds p _ (digits (initial c.x c.y))]

end Rule30.Two.Six.Cell
