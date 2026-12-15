import Rule30.ForwardLoomSeamFamily

/-! Two equal high contacts, twenty ticks apart. Each separately
controls the later mark, by changing a different stored quantity. -/
namespace Rule30.ForwardLoom.Seam
open Watched Watched.Control

theorem earlier (k l : Nat) :
    let z := run (seed (positive k l)) (early k)
    z 1=true ∧ changeOne z=run (seed (full k l)) (early k) := by
  let v := true::List.replicate l true
  have a := ((entered k).delivery (false::v)).2.2.2.2.2.2
  have b := (entered k).edit false v
  have c : early k=readTime (lead k)+1 := by simp [early,readTime,lead];omega
  rw [c]
  dsimp only
  rw [run_add _ _ 1]
  exact ⟨a,by rw [←run_add];exact b⟩

theorem later (k l : Nat) :
    let z := run (seed (positive k l)) (actual k)
    z 1=true ∧ changeOne z=run (seed (skipped k l)) (actual k) := by
  let v := List.replicate l true
  have a := ((rank_low k).delivery (true::v)).2.2.2.2.2.2
  have b := (rank_low k).edit true v
  rw [List.append_assoc,List.singleton_append] at a b
  rw [List.append_assoc,List.singleton_append] at b
  have c : actual k=readTime (lead k++[false])+1 := by
    simp [actual,readTime,lead];omega
  rw [c]
  dsimp only
  rw [run_add _ _ 1]
  exact ⟨a,by rw [←run_add];exact b⟩

theorem veto (k l t : Nat) (h : t=early k ∨ t=actual k) :
    let x := seed (positive k l)
    let y := changeOne (run x t)
    run x t 1=true ∧ (∀s<t,¬alarm.fires (run x s)) ∧
      ¬alarm.eventually y ∧
      ∀m,returned (run y (total (positive k l)-t+10*m))=loop := by
  have r : ∃b : Bool,
      let x := run (seed (positive k l)) t
      x 1=true ∧ changeOne x=run (seed (trials k l b b)) t := by
    rcases h with rfl|rfl
    · exact ⟨true,earlier k l⟩
    exact ⟨false,later k l⟩
  obtain ⟨b,u,v⟩ := r
  have a : t<whenSent k := by unfold early actual whenSent at *;omega
  have d : total (positive k l)=total (trials k l b b) := by
    rw [total,total,positive,(dimensions _ _ _ _).1,(dimensions _ _ _ _).1]
  have g : t<total (positive k l) := by
    rw [total,positive,(dimensions _ _ _ _).1]
    unfold whenSent at a;omega
  dsimp only
  rw [v]
  refine ⟨u,fun _ h => (sends k l).2.1.2 _ (by omega),?_,?_⟩
  · rintro ⟨s,e⟩
    exact silent (miss k l b) ⟨t+s,by rw [run_add];exact e⟩
  intro m
  rw [←run_add,show t+(total (positive k l)-t+10*m)=total (trials k l b b)+10*m by omega,
    continuing (miss k l b)]

end Rule30.ForwardLoom.Seam
