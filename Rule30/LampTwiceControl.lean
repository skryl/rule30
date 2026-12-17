import Rule30.LampTwiceWarning

/-!
The gate reads a bit that is already on site five. Varying its
value alone can test both branches. The enabled case compares with
the old bit on the adjacent site. The disabled case ignores this input.
-/
namespace Rule30.Quick.LampTwice

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

/-- Start at a high gate. The sampled row itself is tick zero.
A positive comparison means a low answer and the longer delay. -/
structure Output (v : Row) (p : Prop) : Prop where
  gateHigh : (gate true).fires v
  copies : run v 1 1=true ∧ run v 1 2=true
  computes : Pace.Computes (run v 2)
  alarm : Quick.alarm.fires (run v 8) ↔ p
  register : run v 9 1=run v 9 2 ∧ (run v 9 1=false ↔ p)
  early : Pace.clocked.fires (run v 10) ↔ ¬p
  delay : p → Pace.clocked.fires (run v 18)

variable {x y : Nat} {v : Row} {p q : Prop}

theorem Output.iff (o : Output v p) (e : p ↔ q) : Output v q :=
  ⟨o.gateHigh,o.copies,o.computes,o.alarm.trans e,
    ⟨o.register.1,o.register.2.trans e⟩,o.early.trans (not_congr e),fun a => o.delay (e.mpr a)⟩

theorem output (a : (gate true).fires v) (e : step v=row y) (b : Pace.Active y) :
    Output v (mark y=true) := by
  have f (n : Nat) : run v (1+n)=run (row y) n := by
    rw [run_add]
    exact congrArg (fun u => run u n) e
  have k : run v 1 1=true ∧ run v 1 2=true := by
    change step v 1=true ∧ step v 2=true
    rw [e]
    exact ⟨b.2,b.1.1.trans b.2⟩
  have c : Pace.Computes (run v 2) := by
    rw [show 2=1+1 by decide,f];exact Pace.computes b
  refine ⟨a,k,c,?_,?_,?_,?_⟩
  · rw [show 8=1+7 by decide,f,b.1.readout]
    exact and_iff_right rfl
  · rw [show 9=1+8 by decide,f,b.1.pass]
    refine ⟨b.1.next.1.symm,?_⟩
    change enable (Quick.next y)=false ↔ _
    rw [b.1.update,nand,Bool.not_eq_false']
    rfl
  · rw [show 10=1+9 by decide,f,Pace.timing b.1,and_iff_right (show 9%8=1 by decide)]
    change enable (Quick.next y)=true ↔ _
    rw [b.1.update,nand,Bool.not_eq_true',mark]
    simp
  intro d
  rw [show 18=1+17 by decide,f,Pace.timing b.1]
  refine ⟨rfl,?_⟩
  change enable (Quick.next (Quick.next y))=true
  rw [b.1.next.update,b.1.update]
  change nand (!mark y) _=true
  rw [d];rfl

theorem response (h : Ready x) (g : (gate true).fires (run (row x) 7)) (b : Bool) :
    let u := run (row x) 7
    Output (set u b) (armed u=true ∧ u 4≠b) := by
  obtain ⟨y,e,a,m⟩ := read h g b
  apply (output ((sameGate _ b true).mpr g) e a).iff
  rw [m,Bool.and_eq_true]
  cases run (row x) 7 4 <;> cases b <;> simp

/-- This statement needs only an open gate. It holds even when
the actual value did not change and no alarm followed. -/
theorem compare (h : Ready x) (t : Nat) (g : enabled (run (row x) t)) (b : Bool) :
    Output (set (run (row x) t) b) (run (row x) (t-1) 5≠b) := by
  obtain ⟨l,k,e⟩ := saved h g
  rw [←e]
  have w := k.1
  have q := ((gate_iff _ _).mp w).1
  have r := h.phase (t/8) (t%8) (by omega)
  rw [show 8*(t/8)+t%8=t by omega] at r
  rw [r,center,clock,Nat.mod_mod] at q
  have a : t%8=7 := by simpa using q
  obtain ⟨j,rfl⟩ : ∃ j, t=8*j+7 := ⟨t/8,by omega⟩
  rw [run_add,h.round] at w k ⊢
  exact (response (h.stable _) w b).iff (and_iff_right k.2)

end Rule30.Quick.LampTwice
