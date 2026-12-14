import Rule30.CompassRecord

/-!
Certificates for finite prefixes of the stationary scanner. The evaluator
uses the kernel's natural-number operations on whole rows. It never
inserts an operand, an output or a replacement bit.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Port.Wake.Prefix

def step (x : Nat) := Nat.xor x (Nat.lor (Nat.shiftRight x 1) (Nat.shiftRight x 2))

def steps (s n : Nat) := Nat.rec (motive := fun _ => Nat) s (fun _ v => step v) n

theorem steps_eq (s n : Nat) : steps s n = evolve s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change step (steps s n) = evolve s (n + 1)
    rw [ih,evolve_add]
    rfl

def append (a : Nat) (b : Bool) := (a <<< 1) ||| b.toNat

def read : Nat → Nat → Nat → Nat
  | 0, _, a => a
  | n+1, s, a =>
    let r := steps (prepend s) 953
    read n (steps r 1681) (append a (r.testBit 1977))

/-- Most significant bit first, measured from the initial row. -/
def observed (w : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => append (observed w k) (run (input w) (2634*k+953) 296)

theorem agrees (w n k : Nat) :
    read n (word w k) (observed w k) = observed w (k+n) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [read,steps_eq,steps_eq,← evolve_add,show k+(n+1)=k+1+n by omega,← ih (k+1)]
    rw [word,observed,measure]
    rfl

theorem correct (w n : Nat) :
    read n (startWord w) 0 = observed w n := by
  simpa only [Nat.zero_add] using agrees w n 0

private theorem newest (a : Nat) (b : Bool) : (append a b).testBit 0 = b := by
  cases b <;> simp [append,Nat.testBit_or,Nat.testBit_shiftLeft]

private theorem earlier (a i : Nat) (b : Bool) :
    (append a b).testBit (i+1) = a.testBit i := by
  have e : b.toNat < 2^1 := by cases b <;> decide
  rw [append,Nat.testBit_or,Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le e (Nat.pow_le_pow_right (by decide) (by omega))),
    Bool.or_false,Nat.testBit_shiftLeft]
  simp


theorem sample (w n k : Nat) (hk : k < n) :
    (observed w n).testBit (n-1-k) = run (input w) (2634*k+953) 296 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [observed]
    by_cases h : k=n
    · subst k
      rw [show n+1-1-n=0 by omega,newest]
    rw [show n+1-1-k=n-1-k+1 by omega,earlier,ih (by omega)]

/-- A covered interval certifies the actual cell values on one unedited
orbit per target. Every input has at most 18 bits above the fixed header. -/
def Covers (a b : Nat) :=
  ∀ t : Nat, a ≤ t → t < b → ∃ w : Nat, w < 2^18 ∧ observed w 12 = t

theorem singleton (a w : Nat) (small : w < 2^18)
    (h : read 12 (startWord w) 0 = a) : Covers a (a+1) := by
  intro t lo hi
  rw [show t=a by omega]
  exact ⟨w,small,(correct w 12).symm.trans h⟩

theorem join {a b c : Nat} (p : Covers a b) (q : Covers b c) : Covers a c := by
  intro t lo hi
  by_cases ht : t < b
  · exact p t lo ht
  exact q t (by omega) hi

def Programmed (t w : Nat) :=
  (∀ k, k < 12 → run (input w) (2634*k+953) 296 = t.testBit (11-k)) ∧
  (∀ u, u < 31608 → (alarm.fires (run (input w) u) ↔
    ∃ k, k < 12 ∧ u = 2634*k+953 ∧ t.testBit (11-k) = true))


theorem programmed {w t : Nat} (h : observed w 12 = t) : Programmed t w := by
  have r (k : Nat) (hk : k < 12) :
      run (input w) (2634*k+953) 296 = t.testBit (11-k) := by
    rw [← h]
    exact (sample w 12 k hk).symm
  refine ⟨r,?_⟩
  intro u hu
  rw [reports]
  constructor
  · rintro ⟨k,hk,e⟩
    exact ⟨k,by omega,hk,(r k (by omega)).symm.trans ((measure w k).trans e)⟩
  rintro ⟨k,small,hk,e⟩
  exact ⟨k,hk,(measure w k).symm.trans ((r k small).trans e)⟩

theorem all_programs (c : Covers 0 4096) (t : Nat) (h : t < 4096) :
    ∃ w : Nat, w < 2^18 ∧ Programmed t w := by
  obtain ⟨w,small,e⟩ := c t (Nat.zero_le _) h
  exact ⟨w,small,programmed e⟩

end Rule30.Rotor.Front.Pair.Compass.Port.Wake.Prefix
