import Rule30.ForwardLoomHarvestPath

/-! At each exposed copy change precisely the last symbol of
0001. Either intervention suppresses the first mark forever. The
earlier one changes the later copy to 0000. -/
namespace Rule30.ForwardLoom.Harvest
open Seam Cycle

def early (X : Row) := Recall.reverseAt (run X 14) 2
def lateEdit (X : Row) := Recall.reverseAt (run X 22) 3
def zeroes : Word := [false,false,false,false]

theorem Returns.intact {X : Row} {n : Nat} (h : Returns X n) : Cycle.Safe X := by
  obtain ⟨_,a,k⟩ := h
  exact k.safe (Live.silent a)

theorem Returns.ordinary {X : Row} {n : Nat} (h : Returns X n) (k : Nat) :
    returned (run X (2*n+(18*k+14)))=loop := by
  obtain ⟨_,a,t⟩ := h
  rw [run_add,t.eq]
  exact (Live.issuedAt a k).1

theorem removed {x : Nat} (h : low hot x) : low cut (Recall.toggle x 2) := by
  have e : ∀v∈hot,v ^^^ 4∈cut := by decide +kernel
  rw [low,Recall.toggle,show 32768=2^15 by decide,Nat.xor_mod_two_pow]
  exact e _ h

theorem removedLater {x : Nat} (h : low hotNext x) : low late (Recall.toggle x 3) := by
  have e : ∀v∈hotNext,v ^^^ 8∈late := by decide +kernel
  rw [low,Recall.toggle,show 32768=2^15 by decide,Nat.xor_mod_two_pow]
  exact e _ h

theorem lost {x : Nat} (h : low cut x) :
    returned (lane reader x)=zeroes ∧ east (run (lane reader x) 8)=zeroes ∧
      Returns (lane reader x) 47 := by
  obtain ⟨s,a,f⟩ := send h passcut
  obtain ⟨t,b,j⟩ := arrive a passcutNext
  have m := exposed h (Recall.pre reader Live.supply) zeroes (by decide +kernel)
  simp only [east,zeroes,List.cons.injEq,and_true] at m
  rw [show 8=2*4 from rfl,f.eq]
  refine ⟨?_,exposed a _ _ (by decide +kernel),prepend (f.join j) (returnCut b)⟩
  rw [lane,Recall.line,returned,m.1,m.2.1,m.2.2.1]
  rfl

theorem lostLater {x : Nat} (h : low late x) :
    east (lane later x)=zeroes ∧ Returns (lane later x) 43 := by
  obtain ⟨t,b,j⟩ := arrive h passlate
  exact ⟨exposed h _ _ (by decide +kernel),prepend j (returnLate b)⟩

structure Intervention (X : Row) : Prop where
  first : returned (Harvest.early X)=zeroes
  erased : east (run (Harvest.early X) 8)=zeroes
  second : east (lateEdit X)=zeroes
  safeFirst : Returns (Harvest.early X) 47
  safeSecond : Returns (lateEdit X) 43

theorem veto {x : Nat} (g : low (home false) x) : Intervention (lane terminal x) := by
  obtain ⟨s,a,f⟩ := Harvest.start g
  obtain ⟨t,b,j⟩ := send a passhot
  have k : Harvest.early (lane terminal x)=lane reader (Recall.toggle s 2) := by
    rw [Harvest.early,show 14=2*7 from rfl,f.eq,lane,Recall.line,Recall.change]
    rfl
  have d : lateEdit (lane terminal x)=lane later (Recall.toggle t 3) := by
    rw [lateEdit,show 22=2*(7+4) from rfl,(f.join j).eq,lane,Recall.line,Recall.change]
    rfl
  have h := lost (removed a)
  have l := lostLater (removedLater b)
  rw [←k] at h
  rw [←d] at l
  exact ⟨h.1,h.2.1,l.1,h.2.2,l.2⟩

end Rule30.ForwardLoom.Harvest
