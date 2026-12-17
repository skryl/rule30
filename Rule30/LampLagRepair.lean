import Rule30.LampLagSelect

/-!
A single changed register copy can violate the usual readiness
hypothesis. As long as one copy starts high the wall still advances
on schedule. A full pair and the readiness invariant return in one
round. This also identifies what is actually computed on that round.
-/
namespace Rule30.Quick.LampLag

set_option Elab.async false
set_option maxHeartbeats 25000000
set_option maxRecDepth 14000

abbrev Open (x : Nat) : Prop := (x.testBit 0 || x.testBit 1)=true

/-- If only the second copy is high the result is always high.
If only the first is high the low test uses two extra data bits. -/
def drop (x : Nat) :=
  x.testBit 0 && (if x.testBit 1 then operand x else
    x.testBit 2 && !x.testBit 3 && !x.testBit 4 && (x.testBit 5 || x.testBit 6))

abbrev Repaired (x : Nat) : Prop :=
  (sweep x 7).testBit 0=false ∧ (sweep x 7).testBit 1=enable (Quick.next x) ∧
  Ready (Quick.next x) ∧ enable (Quick.next x)=(!drop x)

private theorem table : ∀ i : Fin 2048, Open i.val → Repaired i.val := by decide +kernel

variable {x : Nat}

theorem Open.repaired (p : Open x) : Repaired x := by
  let y := x%2^11
  have a : Agree x y 11 := Agree.truncate x 11
  have b : Agree (sweep x 7) (sweep y 7) 4 := a.sweep
  have c : Agree (Quick.next x) (Quick.next y) 3 := a.sweep
  have e : Open y := by rw [Open,←a 0 (by decide),←a 1 (by decide)];exact p
  unfold Repaired Ready enable drop operand
  rw [b 0 (by decide),b 1 (by decide),c 0 (by decide),c 1 (by decide),c 2 (by decide),
    a 0 (by decide),a 1 (by decide),a 2 (by decide),a 3 (by decide),
    a 4 (by decide),a 5 (by decide),a 6 (by decide)]
  exact table ⟨y,Nat.mod_lt _ (by decide)⟩ e

theorem Open.next (p : Open x) : Ready (Quick.next x) := p.repaired.2.2.1

theorem Open.partial (p : Open x) (n : Nat) (l : n≤8) :
    run (row x) n=state n (sweep x n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run,ih (by omega),one,sweep]
    intro e
    rw [show n=7 by omega]
    exact p.repaired.1

theorem Open.pass (p : Open x) : run (row x) 8=row (Quick.next x) :=
  p.partial 8 (by decide)

theorem Open.gates (p : Open x) (b : Bool) (t : Nat) (l : t<8) :
    (gate b).fires (run (row x) t) ↔ t=7 ∧ enable (Quick.next x)=b := by
  rw [gate_iff,p.partial t (by omega),center,edge,show (2:Int)=1+↑(1:Nat) by decide,
    right,clock,Nat.mod_eq_of_lt l]
  by_cases e : t=7
  · rw [e,p.repaired.1,p.repaired.2.1];simp
  simp [e]

theorem Open.clocked (p : Open x) (t : Nat) (l : t<8) :
    Pace.clocked.fires (run (row x) t) ↔ t=1 := by
  have e : Pace.Sync (state t (sweep x t)) ↔ t=1 :=
    (show ∀ i : Fin 8, Pace.Sync (state i.val 0) ↔ i.val=1 by
      unfold Pace.Sync;decide +kernel) ⟨t,l⟩
  rw [Pace.fires,p.partial t (by omega),e,edge]
  refine and_iff_left_of_imp ?_
  intro h
  rw [h,sweep,Watched.tick_zero,sweep,localRule,show clock 0=true by decide,p]
  rfl

theorem opened (a : Pace.Active x) (i : Fin 4) : Open (x ^^^ 2^i.val) := by
  have q : x.testBit 0=true := a.2
  rw [Open,Nat.testBit_xor,Nat.testBit_xor,a.1.1,q,Nat.testBit_two_pow,Nat.testBit_two_pow]
  by_cases h : i.val=0
  · rw [h]; decide
  rw [decide_eq_false h]
  rfl

theorem active (h : high x=true) : Pace.Active x := by
  rw [high,Bool.and_eq_true] at h
  exact ⟨⟨h.2.trans h.1.symm,fun e => Bool.noConfusion (e.symm.trans h.1)⟩,h.1⟩

theorem copies (a : Pace.Active x) : high x=true := by
  rw [high,Bool.and_eq_true];exact ⟨a.2,a.1.1.trans a.2⟩

theorem high_iff (h : Ready x) : high x=true ↔ enable x=true := by
  simp [high,enable,h.1]

end Rule30.Quick.LampLag
