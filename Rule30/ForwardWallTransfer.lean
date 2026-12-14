import Rule30.ForwardWallGrowth

/-!
The observation gap preserves any substitution on the nine cells.
At the phase wrap the gap is 64 ticks shorter than a full prefix period.
The local 64-tick identity for every initial word supplies the missing ticks.
-/
namespace Rule30.ForwardWall
open RingScan

def Word.undo (w : Word) : Word :=
  let c := !w.h.c
  let b := w.h.b ^^ c
  let d := w.h.d ^^ (b || c)
  let g := w.h.g ^^ (d || b)
  let a := w.h.a ^^ (g || d)
  let y := w.p.y ^^ (a || g)
  let z := w.p.z ^^ (y || a)
  let u := w.p.u ^^ (z || y)
  let v := w.p.v ^^ (u || z)
  ⟨⟨c,b,d,g,a⟩,y,z,u,v⟩

theorem Word.cancel (w : Word) : w.tick.undo=w := by
  simp [undo,tick,Head.tick,Bool.xor_assoc]

theorem Word.injective (v w : Word) (n : Nat) (h : v.after n=w.after n) : v=w := by
  induction n with
  | zero => exact h
  | succ n ih =>
    have u := congrArg undo h
    rw [after,after,cancel,cancel] at u
    exact ih u

theorem Word.every (w : Word) : w.after 64=w := by
  apply Word.injective _ _ w.h.delay
  rw [←Word.add,Nat.add_comm,Word.add]
  have h : (w.after w.h.delay).h.ready := by rw [head]; exact w.h.align.2
  rw [← Word.encode _ h,State.restored]

def gap (r n : Nat) := sweep r (n+1)-(sweep r n+8)

theorem gap_date (r n : Nat) (b : Slot) : visit r n b+8+gap r n=visit r (n+1) b := by
  have := interval r n
  unfold gap visit
  omega

theorem gap_cases (r n : Nat) :
    gap r n=jump (width r n) ∨ (gap r n+64=jump (width r n) ∧ phase (n+1)=0) := by
  have := large (width r n)
  unfold gap sweep phase
  rw [start]
  omega

def elapsed (r n k : Nat) := sweep r (n+k)-sweep r n

theorem elapsed_step (r n k : Nat) :
    elapsed r n (k+1)=elapsed r n k+8+gap r (n+k) := by
  have e : sweep r n≤sweep r (n+k) := by
    by_cases h : k=0
    · simp [h]
    have := order r (show n<n+k by omega)
    omega
  have := interval r (n+k)
  unfold elapsed gap
  rw [←Nat.add_assoc]
  omega

variable {x y : Tape} {r n : Nat} {b : Slot}

theorem landing
    (p : Through y (steps x (visit r n b+8)) (b.base+1)) :
    Through (steps y (gap r n)) (steps x (visit r (n+1) b)) (b.base+1) := by
  rw [←gap_date,steps_add x (visit r n b+8)]
  exact p.time _

theorem Active.transport (a : Active x r n b)
    (p : Through y (steps x (visit r n b+8)) (b.base+1)) :
    strip (steps y (gap r n)) b.base=strip y b.base := by
  have m := a.bound
  have full : Through (steps y (jump (width r n))) y (b.base+9) :=
    fun _ h => stable y _ (by omega)
  rcases gap_cases r n with h|⟨h,z⟩
  · rw [h];exact full.word
  have d : Drive (steps x (visit r (n+1) b)) b.base 64 := by
    rw [visit,sweep,z,Nat.add_zero,steps_add]
    exact a.older.running.settled
  have law := ((landing p).drive d).law (Nat.le_refl 64)
  rw [←steps_add,h,Word.every] at law
  exact law.symm.trans full.word

theorem Active.substitution (a : Active x r n b)
    (p : Through y (steps x (visit r n b)) (b.base+1)) :
    Through (steps y (8+gap r n)) (steps x (visit r (n+1) b)) (b.base+1) ∧
    strip (steps y (8+gap r n)) b.base=(strip y b.base).after 8 := by
  have e : Through (steps y 8) (steps x (visit r n b+8)) (b.base+1) := by
    rw [steps_add]
    exact p.time _
  rw [steps_add]
  exact ⟨landing e,(a.transport e).trans ((p.drive a.drive).law (by decide))⟩

/-- This holds at every subsequent visit after changing any cells beyond
the driving pair, as long as the indicated word was written in ready form. -/
theorem Active.follow (a : Active x r n b)
    (p : Through y (steps x (visit r n b)) (b.base+1))
    {s : State} (e : strip y b.base=s.word) (k : Nat) :
    Through (steps y (elapsed r n k)) (steps x (visit r (n+k) b)) (b.base+1) ∧
    strip (steps y (elapsed r n k)) b.base=(s.advance k).word := by
  induction k with
  | zero => simpa [elapsed,steps,State.advance] using And.intro p e
  | succ k ih =>
    have h := (a.later (Nat.le_add_right n k)).substitution ih.1
    rw [elapsed_step,Nat.add_assoc,steps_add y,←Nat.add_assoc n]
    refine ⟨h.1,?_⟩
    rw [h.2,ih.2,State.advance]
    exact (State.physical _).2.2

end Rule30.ForwardWall
