import Rule30.LampFifthBound

/-!
Fix the site in advance, but allow the date to depend on the whole
input. Only site five works universally for the third gate under a
one-tick restoration. No positive site can do this for the fourth
gate on all eligible inputs, even with an arbitrary single flip.
-/
namespace Rule30.Quick.LampFifth

open LampLag (Candidate)
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000

def Universal (i : Int) :=
  ∀ x, Candidate x → ∃ t, 1≤t ∧ t≤7 ∧ Can (row x) i t

private def exampleAt : Nat → Nat
| 0 => 303
| 1 => 227
| 2 => 303
| 3 => 235
| 5 => 907
| 6 => 487
| 7 => 291
| _ => 3

private theorem outside (j : Nat) (l : 9≤j) (d : Nat) (a : d≤7) :
    run (row 3) d (1+↑j)=false := by
  have h : Ready 3 := by decide
  have q : sweep 3 d<2^9 :=
    (show ∀ t : Fin 8, sweep 3 t.val<2^9 by decide +kernel) ⟨d,by omega⟩
  rw [h.partial d (by omega),right]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le q
    (Nat.pow_le_pow_right (by decide) l))

theorem unique (i : Int) (a : 1≤i) : Universal i ↔ i=5 := by
  constructor
  · intro h
    obtain ⟨j,rfl⟩ : ∃ j : Nat, i=1+↑j := ⟨(i-1).toNat,by omega⟩
    by_cases g : 9≤j
    · obtain ⟨t,l,r,e,_⟩ := h 3 (by decide +kernel)
      exact (e ((outside _ g t r).trans (outside _ g _ (by omega)).symm)).elim
    have e : ∀ b : Fin 9, b.val≠4 →
        Candidate (exampleAt b.val) ∧
        ∀ t : Fin 8, 1≤t.val → works (exampleAt b.val) b.val t.val=false := by
      decide +kernel
    by_cases q : j=4
    · omega
    obtain ⟨p,k⟩ := e ⟨j,by omega⟩ q
    obtain ⟨t,l,r,f⟩ := h _ p
    exact Bool.noConfusion ((k ⟨t,by omega⟩ l).symm.trans ((works_iff p.1.1 j r).mpr f))
  rintro rfl x p
  exact ⟨_,predicts x p⟩

/-- Three short instructions followed by a low. -/
abbrev Four (x : Nat) := Pace.Active x ∧ mark x=false ∧ Candidate (Quick.next x)

private def earlier : Nat → Nat
| 0 => 231
| 1 => 943
| 2 => 995
| 3 => 251
| 4 => 299
| 5 => 1027
| 6 | 7 | 8 | 10 => 231
| 9 | 11 => 255
| 12 | 13 | 14 | 15 | 16 => 151
| 17 => 119
| _ => 79

private theorem table : ∀ j : Fin 32, Four (earlier j.val) ∧
    ∀ t : Fin 8, 1≤t.val → late (earlier j.val) j.val t.val=false := by decide +kernel

private theorem tooFar (i : Int) (h : 33≤i) (t : Nat) (l : 1≤t) (r : t≤7) :
    ¬Longer (copy (row 79) i t) t := by
  have p : Four 79 := by decide +kernel
  have f := (LampLag.cycle p.2.2.1 p.2.2.2).dates.2.2.2.1
  rw [←p.1.1.pass,←run_add,show 8+23=t+(31-t) by omega,run_add] at f
  have same (k : Int) (a : k≤2) :
      run (copy (row 79) i t) (31-t) k=run (run (row 79) t) (31-t) k := by
    apply light_cone
    intro j _ b
    exact if_neg (show j≠i by omega)
  intro d
  have z := d.2 23 (by decide)
  rw [←run_add,show 8-t+23=31-t by omega] at z
  apply z
  rw [alarm,gate_iff,same 0 (by decide),same 1 (by decide),same 2 (by decide)]
  exact (gate_iff _ _).mp f

/-- For each positive site, an enabled input with a fourth-gate
low defeats every first-round substitution date from 1 through 7.
The comparison need not use a stale value. -/
theorem noFourth (i : Int) (a : 1≤i) :
    ∃ x, Four x ∧ ∀ t, 1≤t → t≤7 → ¬Longer (copy (row x) i t) t := by
  by_cases q : 33≤i
  · exact ⟨79,by decide +kernel,tooFar i q⟩
  obtain ⟨j,rfl⟩ : ∃ j : Nat, i=1+↑j := ⟨(i-1).toNat,by omega⟩
  obtain ⟨p,k⟩ := table ⟨j,by omega⟩
  refine ⟨_,p,?_⟩
  intro t l r e
  exact Bool.noConfusion ((k ⟨t,by omega⟩ l).symm.trans ((late_iff p.1.1 j r).mpr e))

end Rule30.Quick.LampFifth
