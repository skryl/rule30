import Rule30.CompletenessSplitWindows

/-!
Question 5.9 of Castronuovo–Dennunzio–Margara.  A width-twelve
neighborhood has offsets −5 through 6.  At circumference twelve every
window sees both pins.  On the line, realizing NAND forces the pins
at least four sites apart and leaves at most eight suitable windows.
-/
namespace Rule30.CompletenessSplit.Twelve

def words : List Nat := [
  0b000001011111, 0b000001111111, 0b000011111110, 0b000101111100,
  0b000101111110, 0b000111111110, 0b001011111000, 0b001111111000,
  0b001111111100, 0b010111111000, 0b011111000001, 0b011111100001,
  0b011111110000, 0b100000101111, 0b110000011111, 0b110000111111,
  0b111000001011, 0b111000001111, 0b111000010111, 0b111000011111,
  0b111100000101, 0b111100001011, 0b111111000010, 0b111111110000]

def rule : Rule 12 := allow 12 words

theorem dies : Dies rule :=
  three (by decide +kernel) (by decide +kernel)

def program : String := "x00001y11111"

def board := ring 12 program

theorem simple : Simple 12 board := by
  have h : ∀ j : Fin 12,
      (tape program j.val = .x ↔ j.val = 0) ∧
      (tape program j.val = .y ↔ j.val = 6) := by decide +kernel
  refine ⟨periodic_ring _ _, ⟨0, ?_⟩, ⟨6, ?_⟩⟩
  · intro i
    refine (h ⟨(i%12).toNat, by omega⟩).1.trans ?_
    dsimp
    omega
  · intro i
    refine (h ⟨(i%12).toNat, by omega⟩).2.trans ?_
    dsimp
    omega

/-- Site and time are fixed separately for each truth table. -/
def place (k : Fin 16) : Nat × Int :=
  [(0,1),(1,1),(1,6),(1,5),(1,0),(1,11),(1,9),(1,2),
   (1,10),(1,4),(0,6),(1,8),(0,0),(1,7),(1,3),(0,5)].getD k.val (0,0)

theorem output : ∀ k a b, see rule board (place k).1 (place k).2 a b = tab k.val a b := by
  decide +kernel

theorem cyclic : StrongCyclic rule := by
  refine ⟨12, board, by decide, simple, ?_⟩
  intro g
  obtain ⟨k, hk⟩ := all_tables g
  exact ⟨(place k).1, (place k).2, fun a b => (output k a b).trans (hk a b)⟩

/-- The zero at index j can be raised while retaining acceptance. -/
def Can (u : Nat) (j : Fin 12) : Prop :=
  digit 12 u j.val = false ∧ ∃ v ∈ words,
    digit 12 v j.val = true ∧
    ∀ k : Fin 12, k ≠ j → digit 12 u k.val = digit 12 v k.val

instance (u : Nat) (j : Fin 12) : Decidable (Can u j) := by
  unfold Can
  infer_instance

theorem separated : ∀ u ∈ words, ∀ j, Can u j → ∀ k, Can u k →
    j = k ∨ j.val + 4 ≤ k.val ∨ k.val + 4 ≤ j.val := by
  decide +kernel

variable {p : Seed}

/-- A hypothetical complete simple line seed must produce NAND
at time one. Compare the three accepted windows for inputs 00, 10
and 01. Each projection was changed at just one site. -/
theorem distance (c : Complete rule p) (ix iy : Int)
    (ux : ∀ i, p i = .x ↔ i = ix) (uy : ∀ i, p i = .y ↔ i = iy) :
    ix + 4 ≤ iy ∨ iy + 4 ≤ ix := by
  have e : Essential (tab 7) := by decide +kernel
  obtain ⟨i, z⟩ := first dies c e
  obtain ⟨⟨j, hj⟩, ⟨k, hk⟩⟩ := both e z
  have read (a b : Bool) (q : tab 7 a b = true) :=
    accepted (words := words) (n := 12) (u := fun h => (p h).eval a b)
      (i := i) ((z a b).trans q)
  obtain ⟨u, hu, base⟩ := read false false rfl
  obtain ⟨v, hv, high⟩ := read true false rfl
  obtain ⟨w, hw, last⟩ := read false true rfl
  dsimp only [Window] at base high last
  have x := (ux _).mp hj
  have y := (uy _).mp hk
  have a : Can u j := by
    refine ⟨?_, v, hv, ?_, ?_⟩
    · rw [← base j, hj]; rfl
    · rw [← high j, hj]; rfl
    intro t ne
    rw [← base t, ← high t]
    cases b : p (i-left 12+t.val) with
    | x => have := (ux _).mp b; omega
    | low | high | y => rfl
  have b : Can u k := by
    refine ⟨?_, w, hw, ?_, ?_⟩
    · rw [← base k, hk]; rfl
    · rw [← last k, hk]; rfl
    intro t ne
    rw [← base t, ← last t]
    cases b : p (i-left 12+t.val) with
    | y => have := (uy _).mp b; omega
    | low | high | x => rfl
  have h : j ≠ k := by intro eq; subst k; rw [hj] at hk; contradiction
  have := separated u hu j a k b
  omega

theorem impossible (s : Simple 0 p) (c : Complete rule p) : False := by
  obtain ⟨ix, ux⟩ := s.2.1
  obtain ⟨iy, uy⟩ := s.2.2
  simp only [Int.natCast_zero, Int.emod_zero] at ux uy
  have sep := distance c ix iy ux uy
  suffices 10 ≤ 8 by omega
  apply capacity (fun j : Fin 8 => see rule p 1 (min ix iy + ↑(left 12) - j.val))
  intro r
  obtain ⟨i, hi⟩ := first dies c (needed r)
  obtain ⟨⟨j, hj⟩, ⟨k, hk⟩⟩ := both (needed r) hi
  have x := (ux _).mp hj
  have y := (uy _).mp hk
  refine ⟨⟨(min ix iy + ↑(left 12) - i).toNat, by omega⟩, ?_⟩
  dsimp
  rw [show min ix iy + ↑(left 12) - ↑(min ix iy + ↑(left 12) - i).toNat = i by omega]
  exact hi

theorem split : StrongCyclic rule ∧ ¬ Strong rule := by
  refine ⟨cyclic, ?_⟩
  rintro ⟨_, _, s, c⟩
  exact impossible s c

end Rule30.CompletenessSplit.Twelve
