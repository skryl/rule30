import Rule30.DoubleRelayBobbinDiagonalPrepare

/-! Joining finite two-counter programs by replacing each halt with
an arbitrary instruction. Until a stop is reached the embedding is
step-for-step exact. -/
namespace Rule30.DoubleRelay.Bobbin.Diagonal
open Two
set_option Elab.async false

variable {Q R : Type}

abbrev Run (p : Q → Instr Q) (s : Config Q) := Halts (Two.step p) (stopped p) s

theorem forward (p : Q → Instr Q) (s : Config Q) :
    Run p s ↔ Run p (Two.step p s) := by
  constructor
  · rintro ⟨n,e⟩
    cases n with
    | zero => exact ⟨0,by
        have a : stopped p s := e
        rw [iterateSource,show Two.step p s=s from Two.fixed a 1]
        exact a⟩
    | succ n => exact ⟨n,e⟩
  rintro ⟨n,e⟩
  exact ⟨n+1,e⟩

def embed (f : Q → R) (s : Config Q) : Config R := ⟨f s.pc,s.x,s.y⟩

def replace (f : Q → R) (endAt : Instr R) : Instr Q → Instr R
  | .halt => endAt
  | .incX q => .incX (f q)
  | .incY q => .incY (f q)
  | .decX n z => .decX (f n) (f z)
  | .decY n z => .decY (f n) (f z)

variable {p : Q → Instr Q} {d : R → Instr R} {f : Q → R} {endAt : Q → Instr R}

theorem embeddedStep (u : ∀ q,d (f q) = replace f (endAt q) (p q))
    (s : Config Q) (e : ¬stopped p s) :
    Two.step d (embed f s) = embed f (Two.step p s) := by
  unfold stopped at e
  simp only [Two.step,embed,u]
  cases a : p s.pc <;> simp [replace] <;> (try contradiction) <;> split <;> rfl

theorem embeddedUntil (u : ∀ q,d (f q) = replace f (endAt q) (p q))
    (s : Config Q) (n : Nat) (h : stopped p (iterateSource (Two.step p) s n)) :
    Run d (embed f s) ↔ Run d (embed f (iterateSource (Two.step p) s n)) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    by_cases e : stopped p s
    · rw [Two.fixed e]
    rw [forward,embeddedStep u s e]
    exact ih _ h

theorem embeddedCopy (u : ∀ q,d (f q) = replace f .halt (p q)) (s : Config Q) :
    Run d (embed f s) ↔ Run p s := by
  have a (s : Config Q) : Two.step d (embed f s)=embed f (Two.step p s) := by
    by_cases e : stopped p s
    · unfold stopped at e
      simp [Two.step,embed,u,e,replace]
    exact embeddedStep (endAt:=fun _ => .halt) u _ e
  apply exists_congr
  intro n
  induction n generalizing s with
  | zero =>
    simp only [iterateSource,stopped,embed,u]
    cases p s.pc <;> simp [replace]
  | succ n ih => rw [iterateSource,a,iterateSource];exact ih _

end Rule30.DoubleRelay.Bobbin.Diagonal
