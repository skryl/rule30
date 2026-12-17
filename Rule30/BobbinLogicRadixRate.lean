import Rule30.BobbinLogicRadixTree

/-! A split into fresh groups of five has a forced refractory sweep
after at most one further immediate split. Quantify this on the
actual run even when the subsequent schedule depends on the input. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Radix
open Branch (Quiet jump)
open Energy (mass threes)
set_option Elab.async false

variable {x : Register}

theorem immediate (a : ¬Quiet x.block) (d : Digit) :
    Fires (branch x d) 0 ↔ ¬5∣mass x.block := by
  change ((∀i,i<0 → _) ∧ ¬Quiet (cluster x)) ↔ _
  rw [cluster.quiet a]
  exact ⟨And.right,fun h => ⟨fun i l => False.elim (by omega),h⟩⟩

theorem third (a : ¬Quiet x.block) (d e : Digit) (p : Fires (branch x d) 0) :
    Quiet (branch (branch x d) e).block := by
  have f : ¬Quiet (branch x d).block := p.2
  apply (cluster.quiet f).mpr
  change 5∣mass (cluster x)
  rw [cluster.massEq a]
  exact Nat.dvd_mul_right _ _

def credit (x : Register) :=
  if jump x.block=0 then 0 else if 5∣mass x.block then 1 else 2

theorem credit.after (a : ¬Quiet x.block) (d : Digit) :
    credit (branch x d)≤1 := by
  have e : 5∣mass (branch x d).block :=
    ⟨_,cluster.massEq a⟩
  simp only [credit,if_pos e]
  split <;> decide

theorem credit.next (a : ¬Quiet x.block) (d : Digit) :
    credit (branch x d)+1≤credit x := by
  have j : jump x.block≠0 := fun e => a (transparent.mpr e)
  by_cases b : 5∣mass x.block
  · have c : jump (branch x d).block=0 := transparent.mp ((cluster.quiet a).mpr b)
    simp only [credit,if_neg j,if_pos c,if_pos b];decide
  have t := after a d
  unfold credit at *
  rw [if_neg j,if_neg b]
  omega

theorem Trace.rate {s : Tape} {t : Nat} {y : Register} (h : Trace x s t y) :
    3*s.length≤2*t+credit x := by
  induction h with
  | done => exact Nat.zero_le _
  | @more x y s k t d a _ ih =>
    rw [List.length_cons]
    cases k with
    | zero =>
      have f : ¬Quiet x.block := a.2
      have p := credit.next f d
      rw [orbit] at ih
      omega
    | succ k =>
      have p := credit.after a.2 d
      omega

theorem Trace.capacity {s : Tape} {t : Nat} {y : Register} (h : Trace x s t y) :
    s.length≤t-t/3 := by
  have p := h.rate
  unfold credit at p
  split at p
  · omega
  split at p <;> omega

end Rule30.ForwardLoom.Bobbin.Fifo.Radix
