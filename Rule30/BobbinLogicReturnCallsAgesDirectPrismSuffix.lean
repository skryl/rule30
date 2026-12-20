import Rule30.BobbinLogicReturnCallsAgesDirectPrism
import Rule30.BobbinLogicTailSeparate

/-! The middle and multiplier always share their output phases. A
suffix that both own at any point must respect the different growth
rates at the next call. No time or width bound enters this argument. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Ages.Fold.Prism
open Action (act below rep)
open Drift (Sends)
open Edge (Ends)
set_option Elab.async false

variable {m v s t u r w x y : Tape} {a k : Nat}

theorem trim (le : a≤k) : Ends (rep v k) (rep v a) := by
  refine ⟨rep v (k-a),?_⟩
  rw [←rep.add,Nat.sub_add_cancel le]

theorem grow (h : Sends s m t (m++rep v a)) (g : Sends t v t (rep v 5))
    (d : a≤3) (l : 0<k) (e : Ends m (rep v k)) :
    Ends m (rep v (k+1)) := by
  have j := Edge.edge (Scale.copies g k) h e
  rw [←rep.mul] at j
  have z := j.trans (trim (a:=k+1+a) (by omega))
  rw [rep.add] at z
  exact z.cancel

theorem separate (h : Sends s m t (m++rep v a)) (g : Sends t v t (rep v 5))
    (d : a≤3) (n : v≠[]) : ¬Ends m v := by
  intro e
  have z (i : Nat) : Ends m (rep v (i+1)) := by
    induction i with
    | zero => simpa only [rep,List.append_nil] using e
    | succ i ih => exact grow h g d (by omega) ih
  have r := (z m.length).size
  rw [Tail.Pulse.volume] at r
  have j := Nat.mul_le_mul_left (m.length+1) (List.length_pos_iff.mpr n)
  rw [Nat.mul_one] at j
  omega

/-- The same statement at an intermediate cut. The right phases on
the remaining sweeps agree even though the left phases need not. -/
theorem after (h : Sends s m t (m++rep v a)) (g : Sends t v t (rep v 5))
    (d : a≤3) (n : v≠[]) (f : Sends r x u (m++rep v a))
    (j : Sends u y u (rep v 5)) : ¬Ends x y := by
  intro e
  have z := (Edge.edge j f e).trans (trim (a:=1+a) (by omega))
  rw [rep.add] at z
  apply separate h g d n
  simpa only [rep,List.append_nil] using z.cancel

theorem less (h : Sends s m t (m++rep v a)) (g : Sends t v t (rep v 5))
    (d : a≤3) (n : v≠[]) (l : v.length≤m.length) : ¬Ends (rep v k) m := by
  rintro ⟨w,e⟩
  have pos := List.length_pos_iff.mpr n
  cases k with
  | zero =>
    rw [rep] at e
    have z := congrArg List.length e
    rw [List.length_nil,List.length_append] at z
    omega
  | succ k =>
    apply separate h g d n
    rw [rep.back] at e
    have p := congrArg List.length e
    rw [List.length_append,List.length_append] at p
    refine ⟨(rep v k).drop w.length,?_⟩
    have z := congrArg (List.drop w.length) e
    rw [List.drop_left,List.drop_append_of_le_length (by omega)] at z
    exact z.symm

theorem before (h : Sends s m t (m++rep v a)) (g : Sends t v t (rep v 5))
    (d : a≤3) (n : v≠[]) (l : v.length≤m.length) (f : Sends r x u (m++rep v a))
    (j : Sends u y u (rep v 5)) : ¬Ends (rep y k) x := by
  intro e
  have z := Edge.edge f (Scale.copies j k) e
  rw [←rep.mul] at z
  cases k with
  | zero =>
    have p := z.size
    have b := List.length_pos_iff.mpr n
    rw [Nat.mul_zero,rep,List.length_nil,List.length_append] at p
    omega
  | succ k =>
    rw [←Nat.sub_add_cancel (show a≤5*(k+1) by omega),rep.add] at z
    exact less h g d n l z.cancel

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Ages.Fold.Prism
