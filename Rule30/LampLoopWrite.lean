import Rule30.LampNandResult
import Rule30.QuickIssue
import Rule30.QuickCone
import Rule30.Locality

/-!
The same cell that supplied a Quick transfer receives a fresh bit.
The physical capture at site two contributes by XOR. The other input
to the XOR is a function of five cells to its east on the capture row.
-/
namespace Rule30.Quick.LampLoop

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 3000000

/-- The eastern input, measured on the row four ticks after launch. -/
def key (v : Row) : Bool :=
  if v 4 then (if v 5 then (v 6 && (v 7 || v 8)) else !v 6) else true

/-- The transfer leaves the capture cell between ones, with either
site four or site five also high. -/
def Shape (v : Row) : Prop :=
  v 0 = true ∧ v 1 = true ∧ v 3 = true ∧ (v 4 || v 5) = true

private theorem shape_table : ∀ x : Fin 512, Ready x.val → transfer x.val = true →
    (sweep x.val 4).testBit 0 = true ∧ (sweep x.val 4).testBit 2 = true ∧
    ((sweep x.val 4).testBit 3 || (sweep x.val 4).testBit 4) = true := by
  decide +kernel

theorem shape {x : Nat} (h : Ready x) (d : transfer x = true) :
    Shape (run (row x) 4) := by
  let y := x%2^9
  have a : Agree x y 9 := Agree.truncate x 9
  have g : Agree y x 9 := fun i l => (a i l).symm
  have p : transfer y = true := by
    unfold transfer enable augend addend at d ⊢
    rw [g 0 (by decide),g 2 (by decide),g 3 (by decide),g 4 (by decide),d]
  have k := shape_table ⟨y,Nat.mod_lt _ (by decide)⟩ (g.ready (by decide) h) p
  have b : Agree (sweep x 4) (sweep y 4) 5 := a.sweep
  rw [h.partial 4 (by decide)]
  refine ⟨rfl,?_⟩
  change (sweep x 4).testBit 0 = true ∧ (sweep x 4).testBit 2 = true ∧
    ((sweep x 4).testBit 3 || (sweep x 4).testBit 4) = true
  rw [b 0 (by decide),b 2 (by decide),b 3 (by decide),b 4 (by decide)]
  exact k

private def patch (a b c d e f : Bool) : Row := fun i =>
  if i=2 then a else if i=4 then b else if i=5 then c else
  if i=6 then d else if i=7 then e else if i=8 then f else true

private theorem table : ∀ a b c d e f : Bool, (b || c) = true →
    run (patch a b c d e f) 4 4 =
      (a ^^ (if b then (if c then (d && (e || f)) else !d) else true)) := by
  decide +kernel

/-- Replacing the capture alone can select either value of the write. -/
theorem write {v : Row} (h : Shape v) (b : Bool) :
    run (put v b) 4 4 = (b ^^ key v) := by
  refine Eq.trans ?_ (table b (v 4) (v 5) (v 6) (v 7) (v 8) h.2.2.2)
  apply light_cone
  intro i lo hi
  obtain ⟨k,rfl,hk⟩ : ∃ k : Nat, i=↑k ∧ k<9 := ⟨i.toNat,by omega,by omega⟩
  match k with
  | 0 => exact h.1
  | 1 => exact h.2.1
  | 2 => rfl
  | 3 => exact h.2.2.1
  | 4 => rfl
  | 5 => rfl
  | 6 => rfl
  | 7 => rfl
  | 8 => rfl
  | _+9 => omega

/-- On the unedited orbit this writes to the source of the transfer. -/
theorem writeBack {x : Nat} (h : Ready x) (d : transfer x = true) :
    run (row x) 8 4 = (row x 4 ^^ key (run (row x) 4)) := by
  have w := write (shape h d) (row x 4)
  have e : put (run (row x) 4) (row x 4) = run (row x) 4 := by
    funext i
    by_cases a : i=2
    · subst i
      exact (h.sends d).1.symm
    exact if_neg a
  rw [e,←run_add] at w
  exact w

end Rule30.Quick.LampLoop
