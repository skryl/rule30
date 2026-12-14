import Rule30.Writeback

/-!
Two independent writable cells in a pulse chain. One is the computed
result of an earlier stage. The other is the raw inhibit bit of a later
NAND. All timing and spacer lengths are independent of both values.
-/
namespace Rule30.Writeback
open Pulse Pulse.Chain

/-- A NAND gate, with external operand c held as the single raw bit !c. -/
def nand (c : Bool) : Stage := ⟨true,[!c]⟩

theorem nand_act (c p : Bool) : (nand c).act p = !(c && p) := by
  cases c <;> cases p <;> decide

/-- One changed physical site in any NAND operand. -/
theorem knob (left : Row) (m : Nat) (xs ys : List Stage) (b c d : Bool) :
    seed left m (xs ++ nand d :: ys) b =
      put (seed left m (xs ++ nand c :: ys) b) (width m xs+1) (!d) := by
  have h (n : Nat) (l : Row) :
      seed l n (nand d :: ys) b = put (seed l n (nand c :: ys) b) 1 (!d) := by
    funext j
    have span : (nand d).span n = (nand c).span n := rfl
    have positive : 1 < (nand c).span n := (nand c).fits n
    by_cases eq : j = 1
    · rw [eq,put,if_pos rfl]
      exact control_site l n (nand d) ys b ⟨0,by simp [nand]⟩
    rw [put,if_neg eq]
    by_cases early : j < (nand c).span n
    · rw [stage_cells _ _ (nand d) _ _ j (by omega),stage_cells _ _ _ _ _ j early]
      by_cases e : j ≤ 0
      · simp [Stage.operand,nand,raw,e]
      simp [Stage.operand,nand,raw,e,show ¬ j.toNat/2 < 1 by omega]
    simp only [seed]
    exact insensitive _ _ _ _ _ _ (by omega)
  exact lift_put m xs b (h _) left

variable {left x : Row} {m : Nat} {xs ys ws : List Stage} {s : Stage} {b c : Bool}

/-- Spatial order is a later continuation xs, the NAND, a choice of
intervening stages ws, then the source stage s with incoming suffix ys. -/
def before (xs ws : List Stage) (c : Bool) := xs ++ (nand c :: ws)

theorem same_width (m : Nat) (xs ws : List Stage) (c d : Bool) :
    width m (before xs ws c) = width m (before xs ws d) := by
  unfold before
  rw [cat,cat m xs (nand d::ws)]
  rfl

theorem distinct (m : Nat) (xs ws : List Stage) (c : Bool) :
    width m xs+1 < width m (before xs ws c) := by
  have positive : 1 < (nand c).span (m+width m xs) := (nand c).fits _
  rw [before,cat,width]
  omega

/-- Intervene in a copy of the source result and the still unread gate.
The altered row still has a complete continuation. -/
def pair (r : Row) (m : Nat) (xs ws : List Stage) (c z d : Bool) : Row :=
  put (put r (width m (before xs ws c)) z) (width m xs+1) (!d)

theorem two_writes
    (h : Same m x (seed left m (before xs ws c ++ s :: ys) b)) (z d : Bool) :
    let t := arrival m (before xs ws c) (s::ys)
    let u := encode s (value ys b) z
    Same m (pair (cell x t) m xs ws c z d)
      (cell (seed left m (before xs ws d ++ u :: ys) b) t) := by
  intro t u j hj
  have after := write h z
  have diff : seed left m (before xs ws d ++ u :: ys) b =
      put (seed left m (before xs ws c ++ u :: ys) b) (width m xs+1) (!d) := by
    simp only [before,List.append_assoc,List.cons_append]
    exact knob _ _ _ _ _ _ _
  have ts : t = arrival m (before xs ws d) (u :: ys) := by
    unfold t arrival
    rw [same_width m xs ws c d]
    rfl
  have separation := distinct m xs ws c
  have separation' := distinct m xs ws d
  rw [pair,put]
  by_cases nearby : j < width m (before xs ws c)
  · have right : j < width m (before xs ws d) := by rwa [← same_width m xs ws c d]
    rw [ts,unused _ _ _ _ _ _ hj right,diff]
    conv => rhs; rw [put]
    split
    · rfl
    rw [← ts]
    exact (after j hj).trans (unused left m (before xs ws c) (u::ys) b j hj nearby)
  rw [if_neg (by omega),diff]
  apply (after j hj).trans
  apply light_cone
  intro k lo hi
  rw [put,if_neg (by omega)]

theorem two_cycles (m : Nat) (xs ws : List Stage) (c d : Bool)
    (s : Stage) (ys : List Stage) (b z : Bool) :
    cycle m (before xs ws c ++ s :: ys) =
      cycle m (before xs ws d ++ encode s (value ys b) z :: ys) := by
  unfold cycle
  rw [cat,cat m (before xs ws d),same_width m xs ws c d]
  rfl

/-- After the two edits, *all* cells from -m to the right return to
the launch phase. Each of the two affected operands is updated
independently. This can be used as a premise of `two_writes` again. -/
theorem two_returns
    (h : Same m x (seed left m (before xs ws c ++ s :: ys) b)) (z d : Bool) (r : Nat) :
    let t := arrival m (before xs ws c) (s::ys)
    let u := encode s (value ys b) z
    let p := cycle m (before xs ws c ++ s :: ys)
    Same m (cell (pair (cell x t) m xs ws c z d) (p-t+r*p))
      (seed left m (before xs ws d ++ u :: ys) b) := by
  intro t u p
  have bound : t ≤ p := in_time _ _ _
  have periods : p = cycle m (before xs ws d ++ u :: ys) := two_cycles _ _ _ _ _ _ _ _ _
  rw [periods] at bound ⊢
  exact resume (two_writes h z d) bound r

/-- The same two writes affect the downstream gate now and on every
later pass. Its result can enter any remaining continuation xs. -/
theorem two_reads
    (h : Same m x (seed left m (before xs ws c ++ s :: ys) b)) (z d : Bool) (r : Nat) :
    let t := arrival m (before xs ws c) (s::ys)
    let p := cycle m (before xs ws c ++ s :: ys)
    let wait := ticks (m+width m xs) (nand c::ws)
    cell (pair (cell x t) m xs ws c z d) (r*p+wait) (width m xs) =
      !(d && value ws z) := by
  intro t p wait
  let u := encode s (value ys b) z
  have periods : p = cycle m (before xs ws d ++ u :: ys) := two_cycles _ _ _ _ _ _ _ _ _
  have ts : t = arrival m (before xs ws d) (u::ys) := by
    unfold t arrival
    rw [same_width m xs ws c d]
    rfl
  have ok : Same m (pair (cell x t) m xs ws c z d)
      (cell (seed left m (before xs ws d ++ u :: ys) b) t) := two_writes h z d
  have fits : Same m (pair (cell x t) m xs ws c z d)
      (cell (seed left m (before xs ws d ++ u :: ys) b)
        (arrival m (before xs ws d) (u::ys))) := by
    rw [← ts]; exact ok
  rw [periods,show wait = ticks (m+width m xs) (nand d::ws) from rfl]
  apply (continue_at (xs:=xs) (ws:=nand d::ws) (ys:=u::ys) fits r).trans
  change (nand d).act (value ws (u.act (value ys b))) = _
  rw [show u.act (value ys b) = z from encode_ok _ _ _,nand_act]

/-- An ordinary pulse stage with no enabled overwrite of its own. -/
def relay : Stage := ⟨false,[]⟩

theorem through_relays (n : Nat) (z : Bool) :
    value (List.replicate n relay) z = z := by
  have keep (p : Bool) : relay.act p = p := by cases p <;> decide
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    change relay.act (value (List.replicate n relay) z) = z
    rw [ih,keep]

/-- In particular the two sites supply a literal NAND with independently
chosen numbers of intervening reads and full rounds. -/
theorem nand_after {n : Nat}
    (h : Same m x (seed left m (before xs (List.replicate n relay) c ++ s :: ys) b))
    (z d : Bool) (r : Nat) :
    let ws := List.replicate n relay
    let t := arrival m (before xs ws c) (s::ys)
    let p := cycle m (before xs ws c ++ s :: ys)
    let wait := ticks (m+width m xs) (nand c::ws)
    cell (pair (cell x t) m xs ws c z d) (r*p+wait) (width m xs) =
      !(d && z) := by
  simpa only [through_relays] using two_reads h z d r

end Rule30.Writeback
