import Rule30.TrackQuorumPursuitTrial

/-! The analogous two-sign check covers a wider band and twice
as many periods. -/
namespace Rule30.TrackQuorum.Pursuit.Record
open Header (reference)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

theorem two {m r : Nat} (v : pairs r m=true) (l : r≤16)
    {i j : Int} (a : -↑r≤i ∧ i≤r) (b : -↑r≤j ∧ j≤r) (u v' : Bool) :
    ∃d,let t := 64+m*d
       t<2198 ∧ run reference (t+1) (i+1)=u ∧ run reference (t+1+1) (j+1)=v' := by
  have first := List.all_eq_true.mp v _ (choice l i a.1 a.2 u)
  have second := List.all_eq_true.mp first _ (choice l j b.1 b.2 v')
  obtain ⟨t,q⟩ := bit (of_decide_eq_true second)
  simp only [Nat.testBit_and,Bool.and_eq_true] at q
  obtain ⟨h,f,d,rfl⟩ := slot q.1.1
  exact ⟨d,f,hit (q:=0) (i:=i) (by omega) h (by omega) u q.1.2,
    hit (i:=j) (by omega) h (by omega) v' q.2⟩

theorem checkedTwo : (List.range 32).all (fun i => pairs 4 (i+1))=true := by decide +kernel

end Rule30.TrackQuorum.Pursuit.Record
