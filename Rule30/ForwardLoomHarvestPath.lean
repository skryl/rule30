import Rule30.ForwardLoomHarvestReset

/-! Follow the selected 0001 twice, or follow the quiet path to
the next ordinary 0001. All decisions use one terminal strip. -/
namespace Rule30.ForwardLoom.Harvest
open Seam Cycle

theorem start {p : Bool} {x : Nat} (h : low (home p) x) :
    ∃y,low (returning p) y ∧ Route (lane terminal x) 7 (lane reader y) := by
  rw [lane,terminal,Cycle.combine]
  exact ⟨_,(reach p h).2,Walk.motion (reach p)
    (Cycle.next (Cycle.next (rhythm _) (rhythm _)) (rhythm _)) rfl h _⟩

theorem send {S T : Set15} {x : Nat} (h : low S x)
    (g : Walk S carry T) :
    ∃y,low T y ∧ Route (lane reader x) 4 (lane later y) := by
  rw [lane,reader,Cycle.combine]
  exact ⟨_,(g h).2,Walk.motion g (rhythm _) rfl h _⟩

theorem arrive {S T : Set15} {x : Nat} (h : low S x)
    (g : Walk S test T) :
    ∃y,low T y ∧ Route (lane later x) 2 (lane refill y) := by
  rw [lane,later,Cycle.combine]
  exact ⟨_,(g h).2,Walk.motion g (rhythm _) rfl h _⟩

theorem coldOutput {x : Nat} (h : low coldNextEnd x) :
    returned (lane refill x)=loop ∧ output (lane refill x)=loop := by
  have m := exposed h (Recall.pre refill Live.supply) [false,false,true,false] (by decide +kernel)
  simp only [east,List.cons.injEq,and_true] at m
  rw [lane,Recall.line,output,returned,m.1,m.2.1,m.2.2.1]
  exact ⟨rfl,rfl⟩

theorem blank {x : Nat} (h : low hot x) : returned (lane reader x)=loop := by
  have m := returnValue (p:=false) h (Recall.pre reader Live.supply)
  simp only [east,List.cons.injEq,and_true] at m
  rw [lane,Recall.line,returned,m.1,m.2.1,m.2.2.1]
  rfl

theorem shift {x : Nat} (h : low hotNext x) : east (lane later x)=loop :=
  exposed h _ _ (by decide +kernel)

theorem unmarked {x : Nat} (g : low (home true) x) :
    Returns (lane terminal x) 54 ∧
    returned (run (lane terminal x) 26)=loop ∧ output (run (lane terminal x) 26)=loop := by
  obtain ⟨s,a,f⟩ := Harvest.start g
  obtain ⟨t,b,j⟩ := send a passcold
  obtain ⟨u,c,k⟩ := arrive b passcoldNext
  have v := (f.join j).join k
  refine ⟨prepend v (returnCold c),?_⟩
  rw [show 26=2*(7+4+2) from rfl,v.eq]
  exact coldOutput c

theorem marked {x : Nat} (g : low (home false) x) :
    returned (run (lane terminal x) 14)=loop ∧
    east (run (lane terminal x) 22)=loop ∧
    Strike (lane terminal x) 13 := by
  obtain ⟨s,a,f⟩ := Harvest.start g
  obtain ⟨t,b,j⟩ := send a passhot
  obtain ⟨u,c,k⟩ := arrive b passhotNext
  rw [show 14=2*7 from rfl,show 22=2*(7+4) from rfl,f.eq,(f.join j).eq]
  exact ⟨blank a,Harvest.shift b,((f.join j).join k).strike (fires c)⟩

end Rule30.ForwardLoom.Harvest
