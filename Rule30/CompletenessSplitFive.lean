import Rule30.CompletenessSplitWindows

/-!
Question 5.6 of Castronuovo–Dennunzio–Margara. Rule 563208 realizes
all sixteen binary functions at one common time with repeated pins,
yet no simple seed on any line or ring can realize them over all time.
-/
namespace Rule30.CompletenessSplit.Five

def words : List Nat := [0b00011, 0b01011, 0b01100, 0b01111, 0b10011]

def rule : Rule 5 := allow 5 words

theorem numbering : ∀ k : Fin 32,
    rule (fun j => digit 5 k.val j.val) = (563208 : Nat).testBit k.val := by
  decide +kernel

theorem dies : Dies rule :=
  two (by decide +kernel) (by decide +kernel)

/-- The jth five-cell block produces truth table j at its middle cell. -/
def program : String :=
  "yyyyy" ++ "yyx11" ++ "yxxy1" ++ "y0x11" ++
  "yyyxx" ++ "yyy11" ++ "yxxyy" ++ "yxx11" ++
  "y00yx" ++ "011yx" ++ "y00yy" ++ "0yx11" ++
  "y00xx" ++ "0xy11" ++ "0yyxx" ++ "y0011"

def board : Seed := fun i =>
  if i < 0 ∨ 80 ≤ i then .low else tape program i.toNat

def site (k : Fin 16) : Int := 5 * ↑k.val + 2

theorem line_output : ∀ k a b, see rule board 1 (site k) a b = tab k.val a b := by
  decide +kernel

theorem ring_output : ∀ k a b, see rule (ring 80 program) 1 (site k) a b = tab k.val a b := by
  decide +kernel

theorem line : Universal rule := by
  refine ⟨board, ⟨.low,Or.inl rfl,0,80,?_⟩, ?_⟩
  · intro i h
    exact if_pos h
  · intro g
    obtain ⟨k, hk⟩ := all_tables g
    exact ⟨1, site k, fun a b => (line_output k a b).trans (hk a b)⟩

theorem circle : Cyclic rule := by
  refine ⟨80, ring 80 program, by decide, periodic_ring _ _, ?_⟩
  intro g
  obtain ⟨k, hk⟩ := all_tables g
  exact ⟨1, site k, fun a b => (ring_output k a b).trans (hk a b)⟩

theorem split : Universal rule ∧ Cyclic rule ∧ ¬ Strong rule ∧ ¬ StrongCyclic rule := by
  refine ⟨line, circle, ?_, ?_⟩
  · rintro ⟨_, _, s, c⟩
    exact (by decide : ¬ 10 ≤ 5) (width dies s c)
  · rintro ⟨_, _, _, s, c⟩
    exact (by decide : ¬ 10 ≤ 5) (width dies s c)

end Rule30.CompletenessSplit.Five
