import Rule30.Simulation

/-!
The temporal input 0 b b 0 acts on site 1 as a set-only latch.
The suffix 0 1 1 1 ... tests it. All successful appends are strings of
ones, so once the original word is exhausted only nonemptiness matters.
The simulation preserves heads and halting, not the multiplicity of trailing ones.
-/
namespace Rule30.Latch

def packet : List Bool → List Bool
  | [] => [false]
  | b :: bs => false :: b :: b :: false :: packet bs

def Trace (x : Row) (s : List Bool) :=
  ∀ t : Nat, run x t 0 = (packet s)[t]?.getD true

theorem shift {x : Row} {b : Bool} {s : List Bool} (h : Trace x (b :: s)) :
    Trace (run x 4) s := by
  intro t
  rw [← run_add, Nat.add_comm]
  exact h (t+4)

def stop : Detector := ⟨-3, [false, true, true, false, false], by decide⟩

theorem stop_iff (x : Row) :
    stop.fires x ↔ x 1 = false ∧ x 0 = false ∧ run x 1 0 = true ∧
      run x 2 0 = true ∧ run x 3 0 = true := by
  have spatial : stop.fires x ↔ x 1 = false ∧ x 0 = false ∧ x (-1) = true ∧
      x (-2) = true ∧ x (-3) = false := by
    constructor
    · intro h
      exact ⟨h ⟨4, by decide⟩, h ⟨3, by decide⟩, h ⟨2, by decide⟩,
        h ⟨1, by decide⟩, h ⟨0, by decide⟩⟩
    · rintro ⟨a, b, c, d, e⟩ ⟨j, hj⟩
      change j < 5 at hj
      match j with
      | 0 => exact e
      | 1 => exact d
      | 2 => exact c
      | 3 => exact b
      | 4 => exact a
      | _ + 5 => omega
  rw [spatial]
  apply and_congr_right
  intro h1
  apply and_congr_right
  intro h0
  have f : run x 1 0 = x (-1) := by simp [run, step, localRule, h0, h1]
  rw [f]
  apply and_congr_right
  intro hm
  have g : run x 2 0 = x (-2) := by
    change localRule (step x (-1)) (run x 1 0) _ = _
    rw [f, hm]
    simp [step, localRule, hm]
  rw [g]
  apply and_congr_right
  intro hmm
  change _ ↔ localRule (run x 2 (-1)) (run x 2 0) _ = _
  rw [g, hmm]
  simp [run, step, localRule, h0, h1, hm, hmm]

def Blank (x : Row) := ∀ i : Int, 0 < i → x i = false

theorem blank_step {x : Row} (h : Blank x) (h0 : x 0 = false) : Blank (step x) := by
  intro i hi
  have hl : x (i-1) = false := by
    by_cases hz : i-1 = 0
    · rwa [hz]
    · exact h _ (by omega)
  simp [step, localRule, hl, h i hi, h (i+1) (by omega)]

theorem hold {x : Row} (h : x 1 = true) (h0 : x 0 = false) : step x 1 = true := by
  simp [step, localRule, h, h0]

-- Two high ticks followed by one low tick preserve a set latch, irrespective
-- of the entire configuration further right.
theorem pulse {x : Row} (h : x 1 = true ∨ Blank x)
    (a : x 0 = true) (b : step x 0 = true) (c : step (step x) 0 = false) :
    step (step (step x)) 1 = true := by
  have aux : step x 1 = false ∨ (step x 2 = false ∧ step x 3 = false) := by
    rcases h with h | h
    · left; simp [step, localRule, a, h]
    · right
      simp [step, localRule, h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide)]
  change localRule (step (step x) 0) (step (step x) 1) (step (step x) 2) = true
  rw [c]
  change localRule false (localRule (step x 0) (step x 1) (step x 2))
    (localRule (step x 1) (step x 2) (step x 3)) = true
  cases h1 : step x 1 <;> cases h2 : step x 2 <;> simp_all [localRule]

theorem active {x : Row} {b : Bool} {s : List Bool} (h : Trace x (b :: s)) :
    ∀ j, j < 4 → ¬ stop.fires (run x j) := by
  intro j hj hf
  obtain ⟨_, h0, h1, h2, h3⟩ := (stop_iff _).1 hf
  rw [← run_add, h] at h1 h2 h3
  rw [h] at h0
  match j with
  | 0 => contradiction
  | 1 => contradiction
  | 2 => contradiction
  | 3 =>
    cases s <;> contradiction
  | _ + 4 => omega

def program (k : Nat) : CTS.Program :=
  ⟨1, by decide, fun _ => List.replicate (k+1) true⟩

def On (x : Row) (m : Nat) :=
  (m = 0 ∧ Blank x) ∨ (0 < m ∧ x 1 = true)

/-- The unread part is followed by m appended ones. Once the original
input has passed, all nonempty all-one tapes have identical futures at the head. -/
def Represents (w : List Bool) (x : Row) : Prop :=
  (∃ s m, w = s ++ List.replicate m true ∧ Trace x s ∧ On x m) ∨
  (∃ m, 0 < m ∧ w = List.replicate m true ∧ ∀ t, run x t 0 = true)

theorem latch_step {x : Row} {s : List Bool} {b : Bool} {m : Nat} (k : Nat)
    (h : Trace x (b :: s)) (on : On x m) :
    On (run x 4) (m + (if b then k+1 else 0)) := by
  have a : x 0 = false := h 0
  have d : run x 3 0 = false := h 3
  cases b with
  | false =>
    have e : step x 0 = false := h 1
    have f : step (step x) 0 = false := h 2
    rcases on with ⟨mz, bl⟩ | ⟨mp, high⟩
    · exact Or.inl ⟨mz, blank_step (blank_step (blank_step (blank_step bl a) e) f) d⟩
    · exact Or.inr ⟨mp, hold (hold (hold (hold high a) e) f) d⟩
  | true =>
    have aux : step x 1 = true ∨ Blank (step x) := by
      rcases on with ⟨_, bl⟩ | ⟨_, high⟩
      · exact Or.inr (blank_step bl a)
      · exact Or.inl (hold high a)
    exact Or.inr ⟨Nat.succ_pos _, pulse aux (h 1) (h 2) d⟩

theorem copies (m n : Nat) : List.replicate (m+n) true =
    List.replicate m true ++ List.replicate n true := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_add, List.replicate_succ, ih, List.replicate_succ, List.cons_append]

theorem pop {k : Nat} {c : CTS.Config (program k)} {b : Bool} {u : List Bool}
    (h : c.tape = b :: u) :
    (CTS.next c).tape = u ++ List.replicate (if b then k+1 else 0) true := by
  cases b <;> simp [CTS.next, h, program]

theorem all_ones {k : Nat} {c : CTS.Config (program k)} {m : Nat}
    (hw : c.tape = List.replicate m true) (hn : ¬ CTS.halted c) :
    ∃ n, 0 < n ∧ (CTS.next c).tape = List.replicate n true := by
  cases m with
  | zero => exact False.elim (hn hw)
  | succ m =>
    rw [List.replicate_succ] at hw
    exact ⟨m + (k+1), Nat.succ_pos _, by rw [pop hw, copies]; rfl⟩

theorem finish {x : Row} (rel : Represents [] x) : stop.fires x := by
  rcases rel with ⟨s, m, eq, h, on⟩ | ⟨m, hm, eq, _⟩
  · have hs : s = [] ∧ m = 0 := by simpa using eq.symm
    rcases hs with ⟨rfl, rfl⟩
    have bl : Blank x := on.elim (fun hh => hh.2) (fun hh => False.elim (by omega))
    exact (stop_iff x).2 ⟨bl 1 (by decide), h 0, h 1, h 2, h 3⟩
  · have := (List.replicate_eq_nil_iff true).mp eq.symm
    omega

theorem advance {k : Nat} {c : CTS.Config (program k)} {x : Row}
    (rel : Represents c.tape x) (hn : ¬ CTS.halted c) :
    Represents (CTS.next c).tape (run x 4) ∧ ∀ j, j < 4 → ¬ stop.fires (run x j) := by
  rcases rel with ⟨s, m, eq, h, on⟩ | ⟨m, _, eq, h⟩
  · cases s with
    | cons b s =>
      refine ⟨Or.inl ⟨s, _, ?_, shift h, latch_step k h on⟩, active h⟩
      rw [List.cons_append] at eq
      rw [pop eq, copies, List.append_assoc]
    | nil =>
      rw [List.nil_append] at eq
      obtain ⟨n, hn', heq⟩ := all_ones eq hn
      have high (t : Nat) : run x (t+1) 0 = true := h (t+1)
      refine ⟨Or.inr ⟨n, hn', heq, ?_⟩, ?_⟩
      · intro t
        rw [← run_add, Nat.add_comm]
        exact high (t+3)
      · intro j _ fire
        obtain ⟨a, b, _⟩ := (stop_iff _).1 fire
        cases j with
        | zero =>
          rcases on with ⟨rfl, _⟩ | ⟨_, hi⟩
          · exact hn eq
          · exact Bool.noConfusion (hi.symm.trans a)
        | succ t => exact Bool.noConfusion ((high t).symm.trans b)
  · obtain ⟨n, hn', heq⟩ := all_ones eq hn
    refine ⟨Or.inr ⟨n, hn', heq, ?_⟩, ?_⟩
    · intro t
      rw [← run_add]
      exact h _
    · intro j _ fire
      exact Bool.noConfusion ((h j).symm.trans ((stop_iff _).1 fire).2.1)

def sim (k : Nat) : Simulation (@CTS.next (program k)) (@CTS.halted (program k)) stop where
  Rel c x := Represents c.tape x
  finish := by
    intro c x h hd
    rw [show c.tape = [] from hd] at h
    exact ⟨0, finish h⟩
  advance := fun h hn => ⟨4, by decide, advance h hn⟩

/-- At each clock boundary the next sample at site zero is the actual head. -/
theorem head {x : Row} {b : Bool} {u : List Bool} (h : Represents (b :: u) x) :
    step x 0 = b := by
  rcases h with ⟨s, m, eq, trace, _⟩ | ⟨m, _, eq, high⟩
  · cases s with
    | cons a s =>
      cases eq
      exact trace 1
    | nil =>
      cases m with
      | zero => contradiction
      | succ m =>
        rw [List.nil_append, List.replicate_succ] at eq
        cases eq
        exact trace 1
  · cases m with
    | zero => contradiction
    | succ m =>
      rw [List.replicate_succ] at eq
      cases eq
      exact high 1

end Rule30.Latch
