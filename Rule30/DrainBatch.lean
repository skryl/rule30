import Rule30.DrainParity

/-! A marked source pass leads to the terminal pulse. In its absence,
the next checkpoint has exactly the new source configuration and a
fresh clock budget. This includes passes over an empty source tape. -/
namespace Rule30.Drain
open Plan (Target)
open CTS (next)
open Machine (Route)

def Sized (v : Tape) := (bits v).length≤clocks v ∧ ∃ k : Nat, clocks v=2^k

variable (p : Target) (q : p.Phase)

theorem grow (v : Tape) (h : Sized v) :
    let u := (machine p).out (.compute,q) 0 v
    Sized u ∧ active u=clocks u ∧ marks u≤active u := by
  obtain ⟨l,k,e⟩ := h
  obtain ⟨b,m,c,a⟩ := budget p q v 0
  dsimp only
  have d := Nat.mul_le_mul_right (capacity p.width) l
  have f := Nat.mul_le_mul_left (clocks v)
    (show 1≤capacity p.width from Nat.le_trans (Nat.le_trans (by decide) p.expands) (enough _))
  rw [Nat.mul_one] at f
  refine ⟨⟨by omega,k+power p.width,?_⟩,a,by omega⟩
  rw [c,e,Nat.pow_add]
  rfl

theorem batch (v : Tape) (h : Sized v) :
    (p.during (source p q v) (bits v).length ∧
      Route (state p q .compute v) (machine p).terminal) ∨
    (¬p.during (source p q v) (bits v).length ∧
      ∃ q' u, Sized u ∧
        iterateSource next (source p q v) (bits v).length=source p q' u ∧
        Route (state p q .compute v) (state p q' .compute u)) := by
  let x := (machine p).out (.compute,q) 0 v
  let j := move p q (bits v).length
  obtain ⟨s,t⟩ := project p q v
  obtain ⟨⟨l,k,e⟩,a,b⟩ := grow p q v h
  have r := compute p q v
  rcases filters p j x k (a.trans e) b with ⟨m,d⟩ | ⟨m,u,g,c,d⟩
  · exact .inl ⟨t.mp m,r.join d⟩
  · refine .inr ⟨fun z => Nat.ne_of_gt (t.mpr z) m,j,u,⟨?_,k,c.trans e⟩,?_,r.join d⟩
    · rw [g,c]
      exact l
    · rw [s]
      exact congrArg (CTS.Config.mk (p:=p.prog) j) g.symm

end Rule30.Drain
