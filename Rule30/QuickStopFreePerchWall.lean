import Rule30.QuickStopFreePerchMark
import Rule30.QuickStopFreeSpanExit

/-! Necessary exclusions on the sensitive waiting boundary
and on every potential backward history of an eventual exit. -/
namespace Rule30.Quick.Stop.Free.Port.Perch

variable {x : Row} {f : Nat → Row}

theorem boundary (h : Span.Boundary x) (t : Nat) : ¬Mark x t := by
  intro b
  obtain ⟨k,v⟩ := (exact h.1).mp ⟨_,b⟩
  exact h.active k v

theorem gap (h : Span.Boundary x) (k : Nat) :
    ∃ j,j<4 ∧ ¬stripe (run x (11*(k+3+2*j))) := by
  apply Classical.byContradiction
  intro u
  apply boundary h (11*k)
  constructor
  · intro r _
    rw [h.stable,idle,idle,show (11*k+r)%11=r%11 by omega]
  intro j l
  rw [show 11*k+33+22*j=11*(k+3+2*j) by omega]
  exact Classical.byContradiction (fun q => u ⟨_,l,q⟩)

theorem exit (h : Span.Exit f) (k : Nat) : ∃ j,j<4 ∧ ¬stripe (f (k+2*j)) := by
  apply Classical.byContradiction
  intro u
  have g := h.history
  have v := g.fast (k+9)
  have p : ∀ i<2+1,issued (f (k+9)) i=false := fun i l => v.2.1.2 _ (by omega)
  have e (j : Nat) (l : j<4) :
      stripe (run (f (k+9)) (11*(2+1+2*j))) := by
    have w := g.move (k+2*(3-j)) (2+1+2*j)
    rw [show k+2*(3-j)+(2+1+2*j)=k+9 by omega] at w
    rw [w]
    exact Classical.byContradiction (fun q => u ⟨_,by omega,q⟩)
  have y := all_four v.1 (k:=2) (by decide) p e
  have m := (quiet v.1 y.1 y.2).2 (k+9)
  exact Bool.false_ne_true (m.symm.trans v.2.1.1)

end Rule30.Quick.Stop.Free.Port.Perch
