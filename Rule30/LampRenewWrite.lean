import Rule30.LampRenewBound

/-!
Every high transfer guarantees a physical write of zero at a high
transfer. This change is reused immediately. Restoring the old value
reverses the command flag without changing the selected date.
-/
namespace Rule30.Quick.LampRenew

open LampNand (transferOf)
open LampLoop (Short Branch Reuse key)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

/-- The same source cell changes from one to zero. Both diagnostics
restore one there. They differ on whether they also alter the clock. -/
structure Overwrite (u : Row) : Prop where
  transfer : Branch u true
  start : Short u
  old : u 4=true
  captured : run u 4 2=true
  eastern : key (run u 4)=true
  written : run u 8 4=false
  reuse : Reuse (run u 8) true
  /-- Changing only the capture restores the old value and delays
  the next instruction by eight further ticks. -/
  earlier : let v := put (run u 4) false
    Pace.Starts v false ∧ run v 4 4=u 4 ∧ Reuse (run v 4) false
  /-- Restoring only the freshly written data leaves both copies
  intact and alters the command at the same next instruction. -/
  later : let v := LampNand.flip (run u 8)
    v 4=u 4 ∧ v 1=true ∧ v 2=true ∧ Pace.Computes (run v 1) ∧
    (Issue.command (run u 9) ↔ ¬Issue.command (run v 1))

variable {x : Nat}

theorem high (h : Ready x) (q : enable x=true) (b : x.testBit 3=true) :
    Short (row x) := by
  apply LampLoop.short ⟨h,q⟩
  simp [mark,operand,b]

theorem overwrite (h : Ready x) (e : changes x=true) : Overwrite (row x) := by
  rw [changes,Bool.and_eq_true,Bool.not_eq_true'] at e
  have b := LampLoop.branch h e.1
  have p : run (row x) 8 4=false := by rw [h.pass];exact e.2
  have k := b.data
  rw [p,Bool.true_xor] at k
  have g : key (run (row x) 4)=true := by simpa using k.symm
  have s := b.reuse ⟨x,h,rfl⟩
  have a := ((Bool.and_eq_true _ _).mp e.1).1
  have q := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp a).1).1
  refine ⟨b,high h q b.source,b.source,b.capture,g,p,s,?_,?_⟩
  · obtain ⟨f,w,r⟩ := LampLoop.selected h a false
    rw [g,Bool.false_xor] at w
    exact ⟨f,w.trans b.source.symm,r⟩
  refine ⟨?_,b.copies.1,b.copies.2,s.other.computes,?_⟩
  · change (!run (row x) 8 4)=row x 4
    rw [p,b.source]
    rfl
  rw [show 9=8+1 by decide,run_add]
  exact s.short rfl

/-- Until this overwrite the same source is high at every round
boundary. There is an actual instruction in each of those rounds. -/
theorem fromHigh (h : Ready x) (d : transferOf true x=true) :
    ∃ i≤7, Overwrite (run (row x) (8*i)) ∧
      ∀ j≤i, run (row x) (8*j) 4=true ∧ Short (run (row x) (8*j)) := by
  obtain ⟨i,l,e,f⟩ := bound h d
  refine ⟨i,l,by rw [h.round];exact overwrite (h.stable i) e,?_⟩
  intro j r
  rw [h.round]
  exact ⟨(f j r).2,high (h.stable j) (f j r).1 (f j r).2⟩

/-- The four-cell signal is tested on every row. A signal promises
the write in its own round or at most seven further rounds later. -/
theorem announced (h : Ready x) {t : Nat} (d : LampNand.lit.fires (run (row x) t)) :
    ∃ i≤7, Overwrite (run (row x) (t+8*i)) ∧
      ∀ j≤i, run (row x) (t+8*j) 4=true ∧ Short (run (row x) (t+8*j)) := by
  obtain ⟨n,rfl,p⟩ := (LampNand.reports h true t).mp d
  change ∃ i≤7, Overwrite (run (row x) (8*n+8*i)) ∧
      ∀ j≤i, run (row x) (8*n+8*j) 4=true ∧ Short (run (row x) (8*n+8*j))
  obtain ⟨i,l,q,f⟩ := fromHigh (h.stable n) p
  refine ⟨i,l,by rw [run_add,h.round];exact q,?_⟩
  intro j r
  rw [run_add,h.round]
  exact f j r

theorem recurring (h : Ready x) (n : Nat) :
    ∃ i, n≤i ∧ i≤n+151 ∧ changes (word x i)=true := by
  obtain ⟨j,l,r,p⟩ := LampNand.recurring true h n
  obtain ⟨k,e,q⟩ := someChange (h.stable j) p
  change j≤n+144 at r
  exact ⟨j+k,by omega,by omega,by rw [word_add];exact q⟩

end Rule30.Quick.LampRenew
