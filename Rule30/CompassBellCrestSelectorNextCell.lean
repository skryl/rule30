import Rule30.CompassBellCrestSelectorNextCheck

namespace Rule30.HiddenTile.Selector.Next
open Ruler (frame)

def Contact (x : Row) (j : Int) (a b c d s : Bool) :=
  Strip x j 49 (word a b c d s) ∧ Pace.seam.On x (j+49)

def Written (x : Row) (j : Int) (c d r : Bool) :=
  x (j+2)=r ∧ x j=(!d) ∧ x (j+1)=((!d) ^^ c)

variable {x : Row} {j : Int} {a b c d r s : Bool}

theorem Contact.read (h : Contact x j a b c d s) :
    x (j+4)=s ∧ x (j+30)=a ∧ x (j+48)=b := by
  obtain ⟨f,g,p⟩ := readers a b c d s
  exact ⟨(h.1 4 (by decide)).trans f,(h.1 30 (by decide)).trans g,
    (h.1 48 (by decide)).trans p⟩

theorem Contact.command (h : Contact x j a b c d s) :
    Strip (frame x 43) j 3 (result a b c d s) := by
  obtain ⟨f,i,l,v⟩ := h
  obtain ⟨y,g⟩ := possible ⟨i,l⟩
  have p := Pace.join (l:=49) (by rw [show j+49-↑(49:Nat)=j by omega];exact f)
    (v.trim y rfl) (small a b c d s)
  rw [show j+49-↑(49:Nat)=j by omega] at p
  exact sound p (List.all_eq_true.mp (checked a b c d s) _ g)

theorem Contact.write (h : Contact x j a b c d s) :
    Written (run x 43) (j+43) c d (action a b s) := by
  obtain ⟨p,q,z⟩ := outputs a b c d s
  have t : ∀ k : Nat,k<3 → run x 43 (j+43+↑k)=(result a b c d s).testBit k := by
    intro k l
    rw [show j+43+↑k=j+↑k+↑(43:Nat) by omega]
    exact h.command k l
  refine ⟨(t 2 (by decide)).trans p,?_,(t 1 (by decide)).trans z⟩
  have f := (t 0 (by decide)).trans q
  rwa [Int.natCast_zero,Int.add_zero] at f

theorem Written.test (h : Written x j c d r) :
    run x 1 (j+1)=action c d r := by
  change localRule (x (j+1-1)) (x (j+1)) (x (j+1+1))=_
  rw [show j+1-1=j by omega,show j+1+1=j+2 by omega,h.1,h.2.1,h.2.2]
  cases c <;> cases d <;> cases r <;> rfl

theorem Written.reverse (h : Written x j c d r) :
    Written (toggle x (j+2)) j c d (!r) := by
  simp only [Written,toggle,if_pos,h.1,if_neg (show j≠j+2 by omega),
    if_neg (show j+1≠j+2 by omega),h.2.1,h.2.2,and_self]

theorem Written.mask (h : Written x j c d r) :
    Written (toggle x (j+1)) j (!c) d r := by
  rw [Written,toggle,if_neg (by omega),h.1,toggle,if_neg (by omega),h.2.1,toggle,if_pos rfl,h.2.2]
  cases c <;> cases d <;> simp

theorem Contact.answer (h : Contact x j a b c d s) :
    run x 44 (j+44)=Next.answer a b c d s := by
  rw [show (44:Nat)=43+1 by decide,run_add,show j+44=j+43+1 by omega]
  exact h.write.test

end Rule30.HiddenTile.Selector.Next
