import Rule30.TrackQuorumPursuitGrid

/-! The finite computation gives a trial at an actual multiple
of the period after tick 64, with arbitrary independent choices
of the three sites. -/
namespace Rule30.TrackQuorum.Pursuit.Record
open Header (reference)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem choice {r : Nat} (l : r≤16) (i : Int) (a : -↑r≤i) (b : i≤r) (u : Bool) :
    signed (16+i).toNat u∈choices r := by
  rw [choices,List.mem_flatMap]
  refine ⟨(i+r).toNat,List.mem_range.mpr (by omega),?_⟩
  rw [show 16-r+(i+r).toNat=(16+i).toNat by omega]
  cases u <;> simp

theorem hit {i : Int} {k q : Nat} (a : -16≤i) (l : 64≤k) (h : k+q<2200) (b : Bool)
    (z : (signed (16+i).toNat b >>> q).testBit k=true) :
    run reference (k+q+1) (i+1)=b := by
  rw [Nat.testBit_shiftRight,signedBit _ _ _ (by omega) (by omega),
    show ((16+i).toNat:Int)-16=i by omega,Nat.add_comm q] at z
  exact z

theorem three {m r : Nat} (v : triples r m=true) (l : r≤16)
    {i j k : Int} (a : -↑r≤i ∧ i≤r) (b : -↑r≤j ∧ j≤r) (c : -↑r≤k ∧ k≤r)
    (u v' w : Bool) :
    ∃d,let t := 64+m*d
       t<2198 ∧ run reference (t+1) (i+1)=u ∧ run reference (t+1+1) (j+1)=v' ∧
       run reference (t+2+1) (k+1)=w := by
  have first := List.all_eq_true.mp v _ (choice l i a.1 a.2 u)
  have second := List.all_eq_true.mp first _ (choice l j b.1 b.2 v')
  have third := List.all_eq_true.mp second _ (choice l k c.1 c.2 w)
  obtain ⟨t,q⟩ := bit (of_decide_eq_true third)
  simp only [Nat.testBit_and,Bool.and_eq_true] at q
  obtain ⟨h,f,d,rfl⟩ := slot q.1.1.1
  exact ⟨d,f,hit (q:=0) (i:=i) (by omega) h (by omega) u q.1.1.2,
    hit (i:=j) (by omega) h (by omega) v' q.1.2,hit (i:=k) (by omega) h (by omega) w q.2⟩

end Rule30.TrackQuorum.Pursuit.Record
