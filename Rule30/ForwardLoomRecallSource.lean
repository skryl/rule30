import Rule30.ForwardLoomRecall

/-! At each vacancy, unfinished records remain ahead of all
second-pass generated records. The 01 at phase two issues 0001. -/
namespace Rule30.ForwardLoom.Recall
open Seam

theorem clear (q : Bool) (z : Word) :
    after (node q (false::false::z)) 2=node (!q) z := by
  cases q <;> simp [after,iterateSource,CTS.next,node,phase,program] <;> decide

theorem accept (z : Word) :
    after (node true (false::true::z)) 2=node false (z++loop) := by
  simp [after,iterateSource,CTS.next,node,phase,program] <;> decide

theorem consume (q b : Bool) (v : Word) (n : Nat) (h : hit q b=false) :
    after (ready q (b::v) n) (cost b)=ready (turn q b) v (n+b.toNat) := by
  cases b
  · exact clear q (train v++pile n)
  cases q
  · contradiction
  change after (node true (false::true::(pad++(train v++pile n)))) (2+2)=_
  rw [combine,accept,List.append_assoc,List.append_assoc,←pile]
  exact clear false (train v++pile (n+1))

variable {u : Word} {n : Nat} {q : Bool} (h : Prefix u q n)
include h

theorem placed (v : Word) : after (beginAt (u++v)) (4*(u++v).length+2*(u.length+n))=
    ready q v n := by
  rw [combine,firstPass]
  induction h generalizing v with
  | empty => rfl
  | @snoc u q n b h e ih =>
    rw [List.append_assoc,List.singleton_append,List.length_append,List.length_singleton,
      show 2*(u.length+1+(n+b.toNat))=2*(u.length+n)+cost b by
        cases b <;> simp [cost] <;> omega,combine,ih,consume _ _ _ _ e]

theorem pending : after (beginAt u) (entryTime u n)=node q (pile n) := by
  have e := placed h []
  rw [List.append_nil,ready,train,List.nil_append] at e
  exact e

theorem length : (train u).length=2*(u.length+n) := by
  have j (v w : Word) : train (v++w)=train v++train w := by
    induction v <;> simp [train, *,List.append_assoc]
  induction h with
  | empty => rfl
  | @snoc u q n b h e ih =>
    rw [j,List.length_append,ih,List.length_append,List.length_singleton]
    cases b <;> simp [train,opt,pair,pad] <;> omega

end Rule30.ForwardLoom.Recall
