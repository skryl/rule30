import Rule30.LampCrossPulse
import Rule30.LampCrossTurn

/-!
A stationary detector announces a pair of opposite writes on every
unedited clock. The second write controls the next NAND decision.
A single reversal at either site reverses the decision and the
following interval. Two reversals cancel at the decision.
-/
namespace Rule30.Quick.LampCross
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000

variable {x n t : Nat} {u : Row} {q : Bool}

theorem sound (h : Ready x) (p : indicator (run (row x) n) t q) :
    n%8=0 ∧ Turn (run (row x) n) t q := by
  have r := (phase h p).1
  refine ⟨r,?_⟩
  have e : run (row x) n=row (word x (n/8)) := by
    rw [←h.round,show 8*(n/8)=n by omega]
  rw [e] at p ⊢
  exact turn (h.stable _) p

theorem chosen (h : Ready x) (p : event x=true) :
    Turn (row x) (pick x) (mark (Quick.next x)) :=
  turn h ((visible h).mpr ⟨p,rfl,rfl⟩)

/-- No resetting the clock and no deadline supplied to the detector.
The listener may start at any ordinary tick. -/
theorem window (h : Ready x) (n : Nat) :
    ∃ j, n≤j ∧ j<n+528 ∧ ∃ t q, Turn (run (row x) j) t q := by
  obtain ⟨i,l,r,p⟩ := recurring h ((n+7)/8)
  refine ⟨8*i,by omega,by omega,?_⟩
  rw [h.round]
  exact ⟨_,_,chosen (h.stable _) p⟩

theorem Turn.control (p : Turn u t q) (a b : Bool) :
    let v := evaluate u t a b
    let m := q ^^ a ^^ b
    (gate true).fires v ∧ run v 1 1=true ∧ run v 1 2=true ∧
    Pace.Computes (run v 2) ∧ (alarm.fires (run v 8) ↔ m=true) ∧
    run v 9 1=(!m) ∧ run v 9 2=(!m) ∧
    (Pace.clocked.fires (run v 10) ↔ m=false) ∧ (m=true → Pace.clocked.fires (run v 18)) := by
  have o := p.comparison a b
  have k := o.register
  have d : run (evaluate u t a b) 9 1=(!(q ^^ a ^^ b)) := by
    generalize run (evaluate u t a b) 9 1=x at k ⊢
    generalize (q ^^ a ^^ b)=y at k ⊢
    cases x <;> cases y <;> simp_all
  exact ⟨o.gateHigh,o.copies.1,o.copies.2,o.computes,o.alarm,d,
    k.1.symm.trans d,o.early.trans (by simp),o.delay⟩

/-- All four continuations have more genuine paired writes. The
ordinary run is a special case with both flags false. -/
theorem Turn.repeats (p : Turn u t q) (a b : Bool) (n : Nat) :
    ∃ j, n≤j ∧ j<n+528 ∧ ∃ r s, Turn (run (step (evaluate u t a b)) j) r s := by
  obtain ⟨y,h,k⟩ := p.returns a b
  rw [k]
  exact window h.1 n

theorem growing (w : List Bool) (n : Nat) :
    ∃ j, n≤j ∧ j≤n+65 ∧
      let v := run (code.row (w++[true])) (8*j)
      (∃ t q, Turn v t q) ∧ v (3+↑(w.length+8*j))=true ∧
        ∀ i>w.length+8*j, v (3+↑i)=false := by
  have h := ready (w++[true])
  obtain ⟨i,l,r,e⟩ := recurring h n
  refine ⟨i,l,r,?_,high w i⟩
  rw [encoded,h.round]
  exact ⟨_,_,chosen (h.stable _) e⟩

end Rule30.Quick.LampCross
