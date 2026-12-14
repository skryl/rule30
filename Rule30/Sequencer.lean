import Rule30.Writeback

/-!
One physical control bit selects a static instruction or a rotating
four-phase sequence. The program works on every input at two ticks per
step. Its two data sites are also inputs to a downstream write.
All sites strictly to the left of the register are unrestricted.
-/
namespace Rule30.Sequencer
open Pulse Writeback

abbrev State := Bool × Bool × Bool × Bool

def cycle (k : Bool) (s : State) : State :=
  let (a,b,c,d) := s
  (a ^^ k, b ^^ (k && !a), c ^^ (a && b), d ^^ (c && (a || b)))

def execute (k : Bool) (s : State) : Nat → State
  | 0 => s
  | n+1 => cycle k (execute k s n)

def word (k : Bool) (s : State) : List Bool :=
  let (a,b,c,d) := s
  [d,c,true,b,a,false,false,k]

def load (left : Row) (k : Bool) (s : State) : Row := fun j =>
  if j < 0 then left j else (word k s)[j.toNat]?.getD false

def seed := load (fun _ => false)

def Ready (x : Row) (k : Bool) (s : State) := ∀ j : Int, 0 ≤ j → x j = seed k s j

theorem fixed (k : Bool) (s : State) (j : Int) (h : j < 0 ∨ 7 < j) :
    seed k s j = false := by
  rcases h with h|h
  · simp [seed,load,h]
  have len : (word k s).length ≤ j.toNat := by simp [word]; omega
  simp [seed,load,show ¬ j < 0 by omega,List.getElem?_eq_none len]

theorem initial (left : Row) (k : Bool) (s : State) :
    Ready (load left k s) k s := by
  intro j hj
  simp [seed,load,show ¬ j < 0 by omega]

private theorem verify : ∀ k a b c d (j : Fin 8),
    cell (seed k (a,b,c,d)) 2 j.val = seed k (cycle k (a,b,c,d)) j.val := by
  decide +kernel

theorem Ready.step {x : Row} {k : Bool} {s : State} (r : Ready x k s) :
    Ready (cell x 2) k (cycle k s) := by
  intro j hj
  have h : cell x 2 j = cell (seed k s) 2 j :=
    light_cone (fun i lo _ => r i (by omega))
  rw [h]
  by_cases large : 7 < j
  · exact (front (L:=7) (fun z hz => fixed k s z (.inr hz)) 2 j large).trans
      (fixed k (cycle k s) j (.inr large)).symm
  simpa [Int.toNat_of_nonneg hj] using verify k s.1 s.2.1 s.2.2.1 s.2.2.2 ⟨j.toNat,by omega⟩

theorem Ready.forever {x : Row} {k : Bool} {s : State} (r : Ready x k s) (n : Nat) :
    Ready (cell x (2*n)) k (execute k s n) := by
  induction n with
  | zero =>
    simp only [Nat.mul_zero, execute]
    exact fun j hj => (start _ _).trans (r j hj)
  | succ n ih =>
    rw [Nat.mul_succ,step_rows,execute]
    exact ih.step

def read (x : Row) : State := (x 4,x 3,x 1,x 0)

variable {x : Row} {k : Bool} {s : State}

theorem Ready.readout (r : Ready x k s) : read x = s := by
  unfold read
  rw [r 4 (by decide),r 3 (by decide),r 1 (by decide),r 0 (by decide)]
  rfl

/-- With a zero control bit, A and B are static and address a repeated
action on the two data cells. -/
theorem static (a b c d : Bool) :
    cycle false (a,b,c,d) = (a,b,c ^^ (a && b),d ^^ (c && (a || b))) := by
  simp [cycle]

/-- Cycle index from the four physical sites. -/
def phase (s : State) : Nat :=
  let (a,b,c,d) := s
  a.toNat + 2 * (a ^^ b).toNat + 4 * (c ^^ a ^^ b).toNat +
    8 * (d ^^ ((a ^^ b) && (a || !c))).toNat

private theorem table : ∀ a b c d : Bool,
    phase (a,b,c,d) < 16 ∧
    phase (cycle true (a,b,c,d)) = (phase (a,b,c,d) + 1) % 16 := by
  decide +kernel

private theorem unique : ∀ a b c d e f g h : Bool,
    phase (a,b,c,d) = phase (e,f,g,h) → (a,b,c,d) = (e,f,g,h) := by
  decide +kernel

theorem bound (s : State) : phase s < 16 :=
  (table s.1 s.2.1 s.2.2.1 s.2.2.2).1

theorem index (s : State) (n : Nat) :
    phase (execute true s n) = (phase s + n) % 16 := by
  induction n with
  | zero => exact (Nat.mod_eq_of_lt (bound s)).symm
  | succ n ih =>
    let a := execute true s n
    have h : phase (cycle true a) = (phase a + 1) % 16 :=
      (table a.1 a.2.1 a.2.2.1 a.2.2.2).2
    rw [execute,h]
    unfold a
    rw [ih,Nat.mod_add_mod,Nat.add_assoc]

theorem visits (r : Ready x true s) (goal : State) (n : Nat) :
    read (cell x (2*n)) = goal ↔ (phase s + n) % 16 = phase goal := by
  rw [(r.forever n).readout,← index]
  constructor
  · exact congrArg phase
  · let p := execute true s n
    exact unique p.1 p.2.1 p.2.2.1 p.2.2.2 goal.1 goal.2.1 goal.2.2.1 goal.2.2.2

/-- Every assignment appears during the first sixteen steps. -/
theorem full (r : Ready x true s) (goal : State) :
    ∃ n : Nat, n < 16 ∧ read (cell x (2*n)) = goal := by
  have hs := bound s
  have hg := bound goal
  refine ⟨(phase goal + 16 - phase s) % 16, Nat.mod_lt _ (by decide), ?_⟩
  rw [visits r]
  omega

theorem period (r : Ready x true s) (n : Nat) :
    read (cell x (2*n)) = s ↔ n % 16 = 0 := by
  have hs := bound s
  rw [visits r]
  omega

/-- The physical interface recurs at every multiple of 32 ticks. -/
theorem Ready.returns (r : Ready x true s) (n : Nat) :
    Ready (cell x (32*n)) true s := by
  have h := (period r (16*n)).mpr (by omega)
  rw [(r.forever _).readout] at h
  have next := r.forever (16*n)
  rw [h,show 2*(16*n) = 32*n by omega] at next
  exact next

private theorem adjacent : ∀ c d e b : Bool,
    (e ^^ (d || c) ^^ ((d ^^ (c || true)) || (c ^^ (true || b)))) =
      (e ^^ !(d ^^ c)) := by decide

/-- The first free cell E to the left is also a register. It toggles
exactly when the two old data cells agree, in either program mode. -/
theorem Ready.out (r : Ready x k s) :
    cell x 2 (-1) = (x (-1) ^^ !(s.2.2.2 ^^ s.2.2.1)) := by
  rw [tick,tick,tick,tick]
  simp only [start]
  change (x (-1) ^^ (x 0 || x 1) ^^ ((x 0 ^^ (x 1 || x 2)) ||
    (x 1 ^^ (x 2 || x 3)))) = _
  rw [r 0 (by decide),r 1 (by decide),r 2 (by decide),r 3 (by decide)]
  exact adjacent s.2.2.1 s.2.2.2 (x (-1)) s.2.1

/-- Replacing just cell C preserves the entire input layout. -/
theorem Ready.replace {a b c d : Bool} (r : Ready x k (a,b,c,d)) (v : Bool) :
    Ready (put x 1 v) k (a,b,v,d) := by
  intro j lo
  rw [put,r _ lo]
  by_cases large : 7 < j
  · rw [if_neg (by omega),fixed _ _ _ (.inr large),fixed _ _ _ (.inr large)]
  have cases8 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases cases8 with h|h|h|h|h|h|h|h <;> subst j <;> rfl

variable {c d : Bool}

private theorem sequence : ∀ c d : Bool,
    execute true (false,false,c,d) 2 = (false,true,!c,d ^^ c) ∧
    cycle true (false,true,!c,d ^^ c) = (true,false,!c,!d) ∧
    cycle true (false,true,c,d ^^ c) = (true,false,c,d) ∧
    execute true (false,false,c,d) 4 = (false,false,!c,d ^^ c) := by
  decide +kernel

/-- A complete sweep increments C+2D with both select cells restored. -/
theorem sweep (r : Ready x true (false,false,c,d)) :
    Ready (cell x 8) true (false,false,!c,d ^^ c) := by
  have h := r.forever 4
  rw [(sequence c d).2.2.2] at h
  exact h

/-- The ordinary result at tick four affects two different physical
outputs. In a separate copy undo that one write to C. At tick six
both D and E have changed, and both copies have the same clock and code.
The intervention can be performed after any number of complete periods. -/
theorem reread (r : Ready x true (false,false,c,d)) (n : Nat) :
    let y := cell x (32*n+4)
    let alt := put y 1 c
    Ready y true (false,true,!c,d ^^ c) ∧
    Ready (cell y 2) true (true,false,!c,!d) ∧
    Ready (cell alt 2) true (true,false,c,d) ∧
    cell y 2 (-1) ≠ cell alt 2 (-1) := by
  have src : Ready (cell x (32*n+4)) true (false,true,!c,d ^^ c) := by
    rw [step_rows]
    have h := (r.returns n).forever 2
    rw [(sequence c d).1] at h
    exact h
  have copy := src.replace c
  have yn := src.step
  have an := copy.step
  rw [(sequence c d).2.1] at yn
  rw [(sequence c d).2.2.1] at an
  dsimp only
  refine ⟨src,yn,an,?_⟩
  rw [src.out,copy.out,put,if_neg (by decide)]
  cases (cell x (32*n+4) (-1)) <;> cases c <;> cases d <;> decide

end Rule30.Sequencer
