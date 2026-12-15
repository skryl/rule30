import Rule30.CompassBellCrestBorrowRest

/-!
At any of the indicated live source commands, zeroing the one
sampled cell in a second orbit changes the final test to strict
comparison of just the two unread quotients, with no shift in
reporting time. In particular it changes a high head decision
exactly in case these two quotients agree.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Borrow
open HiddenTile
open Register (detector)

variable {a : Input} {i : Nat}

theorem original (l : i<a.h) (t : Nat) :
    detector.fires (run (scene a (visit a i)) t) ↔
      tick a (visit a i)+t=time a.h ∧ up a i<down a i+(tap a i).toNat := by
  rw [scene,←run_add,exact,unspent (Nat.le_of_lt l),value l]

theorem altered (l : i<a.h) (t : Nat) :
    detector.fires (run (cleared a i) t) ↔
      tick a (visit a i)+t=time a.h ∧ up a i<down a i := by
  obtain ⟨rs,q⟩ := expose l
  have p := installed a
  rw [show length a.h=(plan a).length from (spanAll a).symm,q] at p
  have z := (Buffer.across _ p).remaining (by rfl)
    (by unfold Buffer.margin;rw [List.length_append];omega) t
  rw [Buffer.clearAt,←run_add,List.length_append,List.length_cons,remain l q,
    show Bool.toNat false=0 by rfl,Nat.add_zero] at z
  rw [cleared,scene,address l q,testAt l,Buffer.siteAt,Buffer.tickAt,z]
  unfold time Buffer.read
  rw [show length a.h=(plan a).length from (spanAll a).symm,q,List.length_append,
    List.length_cons]
  unfold Buffer.duration
  omega

theorem critical (l : i<a.h) :
    (detector.eventually (scene a (visit a i)) ∧ ¬detector.eventually (cleared a i)) ↔
      (a.atStep (visit a i)).tape.head?=some true ∧ up a i=down a i := by
  have p := strict a (prefinal l)
  rw [tickAt] at p
  have d : ∃t,tick a (visit a i)+t=time a.h := ⟨time a.h-tick a (visit a i),by omega⟩
  simp only [Detector.eventually,original l,altered l,sampled l,Option.some.injEq,
    exists_and_right,d,true_and]
  cases tap a i <;> simp <;> omega

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Borrow
