import Rule30.Latch
import Rule30.Stream

namespace Rule30.Latch

def encoding : Encoding where
  left := Stream.encode.left
  right := Stream.encode.right
  start w := Stream.encode.start (packet w)
  data w := Stream.encode.data (packet w)

theorem initialized (w : List Bool) : Represents w (encoding.row w) := by
  obtain ⟨blank, trace⟩ := Stream.stream (packet w)
  exact Or.inl ⟨w, 0, by simp, trace, Or.inl ⟨rfl, blank⟩⟩

def certificate (k : Nat) : CTS.Certificate (program k) where
  encoding := encoding
  detector := stop
  sim := sim k
  init := initialized

/-- A one-phase cyclic tag program which appends k+1 copies of 1 on a 1.
In particular, k=1 allows unbounded growth but the tail is homogeneous. -/
theorem correct (k : Nat) (w : List Bool) :
    Halts CTS.next CTS.halted (CTS.initial (program k) w) ↔
      stop.eventually (encoding.row w) :=
  (certificate k).correct w

def state (k : Nat) (w : List Bool) := iterateSource CTS.next (CTS.initial (program k) w)

private theorem next_state (k : Nat) (w : List Bool) (j : Nat) :
    state k w (j+1) = CTS.next (state k w j) := by
  have go (c : CTS.Config (program k)) :
      iterateSource CTS.next c (j+1) = CTS.next (iterateSource CTS.next c j) := by
    induction j generalizing c with
    | zero => rfl
    | succ j ih => exact ih (CTS.next c)
  exact go _

theorem timeline (k : Nat) (w : List Bool) (j : Nat)
    (live : ∀ i < j, ¬ CTS.halted (state k w i)) :
    Represents (state k w j).tape (run (encoding.row w) (4*j)) ∧
    ∀ t < 4*j, ¬ stop.fires (run (encoding.row w) t) := by
  induction j with
  | zero => exact ⟨initialized w, fun t ht => False.elim (by omega)⟩
  | succ j ih =>
    obtain ⟨rel, quiet⟩ := ih (fun i hi => live i (by omega))
    obtain ⟨rel', quiet'⟩ := advance rel (live j (by omega))
    rw [next_state, Nat.mul_succ, run_add]
    refine ⟨rel', ?_⟩
    intro t ht
    by_cases h : t < 4*j
    · exact quiet t h
    · have q := quiet' (t-4*j) (by omega)
      rwa [← run_add, Nat.add_sub_of_le (by omega : 4*j ≤ t)] at q

/-- At every step through the first halt, the detector is exact and the
next sample reads the head. Between those clocks there are no false alarms. -/
theorem observe (k : Nat) (w : List Bool) (j : Nat)
    (live : ∀ i < j, ¬ CTS.halted (state k w i)) :
    (stop.fires (run (encoding.row w) (4*j)) ↔ CTS.halted (state k w j)) ∧
    (∀ b u, (state k w j).tape = b :: u → run (encoding.row w) (4*j+1) 0 = b) ∧
    (∀ t < 4*j, ¬ stop.fires (run (encoding.row w) t)) := by
  obtain ⟨rel, quiet⟩ := timeline k w j live
  refine ⟨⟨?_, ?_⟩, ?_, quiet⟩
  · intro hf
    by_cases h : CTS.halted (state k w j)
    · exact h
    · exact False.elim ((advance rel h).2 0 (by decide) hf)
  · intro h
    rw [show (state k w j).tape = [] from h] at rel
    exact finish rel
  · intro b u eq
    rw [eq] at rel
    exact head rel

end Rule30.Latch
