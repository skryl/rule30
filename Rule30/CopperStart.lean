import Rule30.CopperActual

/-! Compare equal physical time elapsed from two genuine command
starts. The comparison needs no knowledge of either surviving tape,
except for the fixed prefix z in the true branch. -/
namespace Rule30.Copper
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue (Panel limit launch body)
open Ruler (frame)

def watch (j : Nat) (z : Word) :=
  2^(limit (j+3) z)-launch j (true::z)

def view (q : Panel) (j : Nat) (z w : Word) :=
  q.after (q.deck j w) (watch j z)

variable (q : Panel) (j : Nat) (z u v : Word)

theorem separate (t : Nat) :
    Rightmost (frame (q.deck j (true::u)) t) (frame (q.deck j (false::v)) t)
      (q.tap (j+1)) := by
  apply Ruler.front
  have h := different q j [] (true::u) (false::v) 1
  simp only [List.nil_append,limit,List.length_nil,Nat.mul_zero,Nat.add_zero] at h
  apply h <;> simp [body,Bool.toNat] <;> omega

theorem scale :
    watch j z=2^j*(2^(3+3*z.length)-(7+8*body z)) := by
  rw [watch,limit,Queue.formula,body,show j+3+3*z.length=j+(3+3*z.length) by omega,
    Nat.pow_add,Nat.mul_sub]
  simp [Bool.toNat,show 4+2+8*body z+1=7+8*body z by omega]

theorem elapsed :
    2^j≤watch j z ∧ watch j z<2^limit (j+3) z := by
  have a := Queue.range (j+3) z
  have b := Queue.pop j true z
  have c := Queue.range j (true::z)
  rw [show Queue.skip j true=2^j from rfl] at b
  unfold watch
  omega

theorem transfer :
    view q j z (true::(z++u))=q.deck (limit (j+3) z) u := by
  have a := Queue.range j (true::z)
  rw [Queue.consLimit] at a
  rw [view,watch,Queue.Panel.deck,q.clock,←List.cons_append,Queue.added,
    Queue.consLimit,Nat.add_assoc,Nat.add_sub_of_le a.2,Queue.Panel.deck,
    Queue.formula,Nat.mul_succ]

theorem high :
    q.touch (view q j z (true::(z++u))) (limit (j+3) z) := by
  rw [transfer]
  exact q.touched ..

theorem low :
    q.touch (view q j z (false::v)) (j+1) := by
  have d : j+1+2≤limit (j+3) z := by unfold limit;omega
  have h := high q j z []
  have e : Rightmost (view q j z (true::(z++[]))) (view q j z (false::v))
      (q.tap (j+1)) := separate q j _ _ (q.P*watch j z)
  obtain ⟨_,c,g,_⟩ := reach q _ _ _ h d
  obtain ⟨a,b,_⟩ := q.geometry (j+1)
  have y := (q.blank ..).mp c
  constructor
  · rw [q.blank]
    exact ⟨(e.2 _ (by omega)).symm.trans y.1,
      fun i l p => (e.2 i l).symm.trans (y.2 i l p)⟩
  cases f : view q j z (false::v) (q.tap (j+1))
  · exact False.elim (e.1 (g.trans f.symm))
  rfl

end Rule30.Copper
