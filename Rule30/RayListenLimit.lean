import Rule30.RayListenPacked

/-! A positive even wait forces a different operation at the next visit. -/
namespace Rule30.Listen
open Ruler (frame)
open Transit.West (tick)

variable {x : Row} {j : Int} {t n m : Nat} {a b c d : Bool}

theorem after_clear (off : live x j t=false) (on : live x j (t+1)=true) :
    ¬(frame x (t+1+1) (j+1)=true ∧ frame x (t+1+1) (j+2)=true) := by
  -- Only the first four neighbors and a single extra input to each
  -- inner cell are relevant. The farthest input is unconstrained.
  have general : ∀ a b c d e r : Bool, (a || b)=false →
      (localRule a b c || localRule b c d)=true →
      ¬(localRule (localRule a b c) (localRule b c d) (localRule c d e)=true ∧
        localRule (localRule b c d) (localRule c d e) r=true) := by decide
  unfold live at off on
  rw [tick,tick,show j+1+1=j+2 by omega,show j+1+2=j+2+1 by omega] at on
  rw [tick,tick,tick,tick,tick,tick,show j+1+1=j+2 by omega,
    show j+1+2=j+2+1 by omega,tick,show j+2+1+1=j+2+2 by omega]
  exact general _ _ _ _ _ _ off on

theorem Choice.heavy (v : Choice x j t n true false) :
    1<n ∧ live x j t=true ∧ frame x t (j+1)=true ∧ frame x t (j+2)=true := by
  obtain ⟨visit,y,parity⟩ := v
  have ne : n≠0 := fun z => Bool.false_ne_true (((visit.immediate.mp z).1).symm.trans y)
  have no : n%2≠1 := by simpa using parity
  have on : live x j t=true := by simp [live,y]
  exact ⟨by omega,on,falls on ((visit.spacing on).clear 1 (by decide) (by omega))⟩

theorem allowed (v : Choice x j t n a b) (w : Choice x j (t+1+n) m c d) :
    Legal a b c d := by
  apply Classical.byContradiction
  intro no
  have p : (a,b)=(true,false) := Decidable.byContradiction (fun ne => no (.inl ne))
  have q : (c,d)=(true,false) := Decidable.byContradiction (fun ne => no (.inr ne))
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj p
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj q
  have r := v.heavy
  have l := r.1
  have f := v.1.spacing r.2.1
  have z := f.clear (n-1) (by omega) (by omega)
  have y := after_clear z (by rw [show t+(n-1)+1=t+n by omega];exact f.last)
  rw [show t+(n-1)+1+1=t+1+n by omega] at y
  exact y w.heavy.2.2

end Rule30.Listen
