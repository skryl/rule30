import Rule30.DoubleTapeCascadePair

/-! At any stage the entire remaining operand can be put under the
control of that one borrower cell. Forcing its value changes no other
cell. The observed digits of the tail are independent of the edit. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction.Cascade
open Ruler

def force (x : Row) (j : Int) (q : Bool) : Row := fun i => if i=j then q else x i

variable {x y : Row} {j : Int} {k : Nat} {ds : List Digit}

theorem Train.copy (t : Train x j ds) (eq : Match y x j ds.length)
    (guard : y (j+1)=true) : Train y j ds := by
  induction ds generalizing x y j with
  | nil => trivial
  | cons d ds ih =>
    rw [List.length_cons] at eq
    obtain ⟨a,b⟩ := t
    have head : Stage y (j-16) d := by
      refine ⟨?_,by rwa [show j-16+17=j+1 by omega]⟩
      intro i hi
      exact (eq _ (by omega) (by omega)).trans (a.1 i hi)
    refine ⟨head,ih b ?_ head.run.2.2⟩
    intro i lo hi
    exact light_cone (fun r low high => eq _ (by omega) (by omega))

theorem Train.force (t : Train x j ds) (q : Bool) : Train (Cascade.force x j q) j ds := by
  cases ds with
  | nil => trivial
  | cons d ds =>
    refine t.copy (fun _ _ hi => if_neg (by omega)) ?_
    have g : Stage x (j-16) d := t.1
    rw [Cascade.force,if_neg (by omega),show j+1=j-16+17 by omega]
    exact g.2

theorem Train.tail (t : Train x j ds) (le : k≤ds.length) :
    Train (frame x (8*k)) (j-16*k) (ds.drop k) ∧
    last x j k=(x j && decide (value (ds.take k)=0)) := by
  induction k generalizing x j ds with
  | zero => simpa [last,Ruler.origin,value]
  | succ k ih =>
    cases ds with
    | nil => simp at le
    | cons d ds =>
      obtain ⟨a,b⟩ := t
      obtain ⟨next,flag⟩ := ih b (by simpa using le)
      have trigger := a.run.2.1
      rw [Int.sub_add_cancel] at trigger
      rw [show 8*(k+1)=8+8*k by omega,add,show j-16*↑(k+1:Nat)=j-16-16*k by omega,
        last.succ,List.drop_succ_cons,List.take_succ_cons,value,flag,trigger,borrow,
        Bool.and_assoc]
      refine ⟨next,?_⟩
      have eq : (decide (d.val=0) && decide (value (ds.take k)=0))=
          decide (d.val+4*value (ds.take k)=0) := by
        rw [Bool.eq_iff_iff,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,
          decide_eq_true_eq]
        omega
      rw [eq]

/-- A raw command override at digit k controls every following stage.
When the remaining operand is zero, the forced bit arrives unchanged
at the terminal ray, regardless of the original lower digits. -/
theorem Train.intervene (t : Train x j ds) (le : k≤ds.length) (q : Bool) :
    let s := ds.drop k
    let y := frame x (8*k)
    let i := j-16*k
    let z := Cascade.force y i q
    (∀ r≠i, z r=y r) ∧ z i=q ∧
    opening z i s.length=value s ∧
    last z i s.length=(q && decide (value s=0)) ∧
    closing z i s.length+q.toNat=value s+4^s.length*(last z i s.length).toNat := by
  have response := ((t.tail le).1.force q).correct
  have now : Cascade.force (frame x (8*k)) (j-16*k) q (j-16*k)=q := if_pos rfl
  rw [now] at response
  exact ⟨fun _ ne => if_neg ne,now,response⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction.Cascade
