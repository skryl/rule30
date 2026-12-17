import Rule30.LampLoopTurns
import Rule30.LampLoopRead

/-!
Separate the timing decision from the use of the data bit. Immediately
after the write, changing site four alone preserves the selected date.
It always changes the instruction field at that date.
-/
namespace Rule30.Quick.LampLoop

open LampNand (flip)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- Time left from the write until the next instruction. -/
def lag (b : Bool) : Nat := if b then 1 else 9

theorem lag_gap (b : Bool) : 8+lag b=1+Pace.gap b := by cases b <;> decide

structure Next (u : Row) (b : Bool) : Prop where
  timing : ∀ t, t≤lag b → (Pace.clocked.fires (run u t) ↔ t=lag b)
  computes : Pace.Computes (run u (lag b))

/-- The two versions differ only at the written site and start with
the same instruction clock. -/
structure Reuse (u : Row) (b : Bool) : Prop where
  actual : Next u b
  other : Next (flip u) b
  different : field (run u (lag b)) ≠ field (run (flip u) (lag b))
  short : b=true → (Issue.command (run u 1) ↔ ¬Issue.command (run (flip u) 1))
  recovery : b=false → run u 3 1=u 4 ∧ run u 5 1=u 4 ∧
    run (flip u) 3 1=(!u 4) ∧ run (flip u) 5 1=(!u 4)

variable {x : Nat} {b : Bool} {u : Row}

theorem next (h : Ready x) (e : enable x=b) : Next (row x) b := by
  constructor
  · intro t l
    rw [Pace.timing h]
    cases b
    · change t≤9 at l
      change _ ↔ t=9
      constructor
      · rintro ⟨a,k⟩
        by_cases f : t=1
        · rw [f,show (1:Nat)/8=0 by decide,word,e] at k
          contradiction
        omega
      intro a
      rw [a]
      exact ⟨rfl,by change enable (Quick.next x)=true;rw [h.update,e];rfl⟩
    change t≤1 at l
    rw [show t/8=0 by omega,word,e,and_iff_left rfl]
    change t%8=1 ↔ t=1
    omega
  have p := Pace.computes (Pace.enters h)
  rw [Pace.enter,e] at p
  cases b
  · rw [show lag false=8+1 by rfl,run_add,h.pass]
    exact p
  exact p

theorem flag (u : Row) : run (flip u) 1 5=(!run u 1 5) := by
  change localRule (flip u 4) (flip u 5) (flip u 6)=(!localRule (u 4) (u 5) (u 6))
  rw [LampNand.flip,if_pos rfl,LampNand.flip,if_neg (by decide),LampNand.flip,if_neg (by decide)]
  cases u 4 <;> cases u 5 <;> cases u 6 <;> decide

theorem reuse (h : Ready x) (e : enable x=b) : Reuse (row x) b := by
  have a := next h e
  have z := (same x).trans e
  have c : Next (flip (row x)) b := by
    rw [LampNand.flip_row]
    exact next (flipped h) z
  refine ⟨a,c,?_,?_,?_⟩
  · cases b
    · exact long h e
    intro bad
    have d : run (row x) 1 5=run (flip (row x)) 1 5 := by
      simp only [field,List.cons.injEq] at bad
      exact bad.2.2.1
    rw [flag] at d
    cases p : run (row x) 1 5 <;> simp [p] at d
  · intro t
    rw [t] at a c
    have l : Pace.clocked.fires (run (row x) 1) := a.computes.1
    have r : Pace.clocked.fires (run (flip (row x)) 1) := c.computes.1
    simp [Issue.command,l,r,flag]
  intro t
  rw [t] at e z
  obtain ⟨l,r⟩ := echo h e
  obtain ⟨p,q⟩ := echo (flipped h) z
  rw [←LampNand.flip_row] at p q
  exact ⟨l,r,p,q⟩

theorem Reuse.marker (r : Reuse u b) :
    let d := Pace.marker (field (run u (lag b)))
    d.fires (run u (lag b)) ∧ ¬d.fires (run (flip u) (lag b)) := by
  dsimp only
  rw [marked r.actual.computes,marked r.other.computes]
  exact ⟨rfl,Ne.symm r.different⟩

/-- Once a transfer has written both the register and site four, the
data bit matters even with the register and the rest of the row fixed. -/
theorem Branch.reuse (p : Branch u b) (h : ∃ x, Ready x ∧ u=row x) :
    Reuse (run u 8) b := by
  obtain ⟨x,r,rfl⟩ := h
  have e := p.copies.1
  rw [r.pass] at e ⊢
  exact LampLoop.reuse r.next e

/-- Reuse also holds on the separate copies that change the capture.
The original capture controls the date as well as the written bit. -/
theorem selected (h : Ready x) (d : transfer x=true) (a : Bool) :
    let v := put (run (row x) 4) a
    Pace.Starts v a ∧ run v 4 4=(a ^^ key (run (row x) 4)) ∧ Reuse (run v 4) a := by
  have p := (Pace.control h d).2.2.2 a
  rw [Pace.input,←run_add] at p
  obtain ⟨y,r,v,l,_⟩ := ((h.sends d).2.2.2.2 a).2.2
  refine ⟨p,write (shape h d) a,?_⟩
  rw [v]
  exact reuse r l

end Rule30.Quick.LampLoop
