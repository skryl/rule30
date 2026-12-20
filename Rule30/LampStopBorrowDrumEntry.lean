import Rule30.LampStopBorrowDrumAlarm

/-!
An independently supplied temporal digit stream can feed the same
detector. Earlier silence remains an explicit hypothesis, with a
sufficient finite-word test. No coordinate or clock reset is needed.
-/
namespace Rule30.LampStop.Borrow.Drum
open Diagonal (Digit)
open Diagonal.Packets (readAt read_injective)
open Script (Job value)

variable {x : Row} {j : Int} {g : Bool} {v : List Job} {T : Nat}

theorem arrive (a : readAt x (j-1)=play v) (s : readAt x (j+1) 0=(false,g)) :
    x=row j x g v := by
  have f : readAt x (j-1)=readAt (row j x g v) (j-1) :=
    a.trans (funext (loaded j x g v)).symm
  funext i
  by_cases w : i<j
  · exact read_injective f i (by omega)
  have q := s.trans (prepared j x g v).live.symm
  simp only [readAt,run,Int.natCast_zero,Int.sub_zero,
    show j+1-1=j by omega,Prod.mk.injEq] at q
  by_cases e : i=j
  · subst i;exact q.1
  by_cases r : i=j+1
  · subst i;exact q.2
  exact (exterior j x g v i (by omega)).symm

theorem entered (a : ∀n,readAt x (j-1) (T+n)=play v n)
    (s : readAt x (j+1) T=(false,g)) :
    run x T=row (j-T) (run x T) g v := by
  apply arrive
  · funext n
    rw [show j-T-1=j-1-↑T by omega,later,a n]
  rw [show j-T+1=j+1-↑T by omega,later,Nat.add_zero,s]

theorem observe (a : ∀n,readAt x (j-1) (T+n)=play v n)
    (s : readAt x (j+1) T=(false,g)) (n : Nat) :
    alarm x j (T+n) ↔ epoch v≤n ∧ n%3=0 ∧ value g v=true := by
  have e : alarm x j (T+n) ↔ alarm (run x T) (j-T) n := by
    rw [alarm_iff,alarm_iff,tag_iff,tag_iff,show j-T-1=j-1-↑T by omega,
      show j-T+1=j+1-↑T by omega,later]
    simp only [later,Nat.add_assoc]
  rw [e,entered a s,all_time]

theorem guarded (a : ∀n,readAt x (j-1) (T+n)=play v n)
    (s : readAt x (j+1) T=(false,g)) (p : ∀t,t<T → ¬tagged x j t) (t : Nat) :
    alarm x j t ↔ T+epoch v≤t ∧ (t-T)%3=0 ∧ value g v=true := by
  by_cases l : t<T
  · exact iff_of_false (fun h => p t l h.1) (by omega)
  have e := observe a s (t-T)
  rw [show T+(t-T)=t by omega] at e
  rw [e]
  have q : epoch v≤t-T ↔ T+epoch v≤t := by omega
  rw [q]

theorem no_tag {u : List Digit} (a : Reads x (j-1) 0 u) (c : Clean u)
    (t : Nat) (l : t+14≤u.length) : ¬tagged x j t := by
  intro h
  have e : (u.drop t).take 14=Plate.word 14 marker := by
    apply List.ext_getElem
    · rw [List.length_take,List.length_drop,Plate.word_length];omega
    intro i _ r
    have b : i<14 := by simpa using r
    have k := a (t+i) (by omega)
    rw [Nat.zero_add] at k
    rw [List.getElem_take,List.getElem_drop,←k,(tag_iff _ _ _).mp h i b]
    exact (mark ⟨i,b⟩).symm
  apply forbidden c t ((u.drop t).drop 14)
  exact (List.take_append_drop 14 (u.drop t)).symm.trans
    (congrArg (fun z => z++(u.drop t).drop 14) e)

theorem prefix_guard {u : List Digit} (r : Reads x (j-1) 0 u)
    (a : ∀n,readAt x (j-1) (u.length+n)=play v n)
    (c : Clean (u++prefixWord v)) :
    ∀t,t<u.length → ¬tagged x j t := by
  have m : Reads x (j-1) 0 (u++prefixWord v) := by
    intro n l
    by_cases h : n<u.length
    · rw [List.getElem_append_left h,r n h]
    have q : n-u.length<epoch v := by unfold epoch;rw [List.length_append] at l;omega
    have e := a (n-u.length)
    rw [show u.length+(n-u.length)=n by omega,play,dif_pos q] at e
    rw [Nat.zero_add,List.getElem_append_right (by omega)]
    exact e
  intro t l
  apply no_tag m c
  rw [List.length_append]
  change t+14≤u.length+epoch v
  rw [timing];unfold guard;omega

end Rule30.LampStop.Borrow.Drum
