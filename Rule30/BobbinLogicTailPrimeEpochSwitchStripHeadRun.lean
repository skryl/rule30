import Rule30.BobbinLogicTailPrimeEpochSwitchStripHeadLocal

/-! The word clock and the physical clock agree over any number
of instructions. Every visit of 00 is counted exactly once. -/
namespace Rule30.WriteChain.Strip.Head

def tape (v : Word) : Nat → Word
  | 0 => v
  | n+1 => rewrite (tape v n)

def elapsed (v : Word) : Nat → Nat
  | 0 => 0
  | n+1 => elapsed v n+(instruction (tape v n)).1

def passed (v : Word) : Nat → Nat
  | 0 => 0
  | n+1 => passed v n+(instruction (tape v n)).2

private def unwind (f : Word → Word) (v : Word) : Nat → Word
  | 0 => v
  | n+1 => unwind f (f v) n

def invert := unwind restore

private theorem undoTape (f : Word → Word) (p : ∀w,f (rewrite w)=w)
    (v : Word) (n : Nat) : unwind f (tape v n) n=v := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tape,unwind,p,ih]

theorem back (v : Word) (n : Nat) : invert (tape v n) n=v := undoTape _ restored v n

theorem delimited {v : Word} (h : Final false v) (n : Nat) :
    Final false (tape v n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact delimiter ih

theorem bounds (v : Word) (n : Nat) : 2*n≤elapsed v n ∧ elapsed v n≤4*n := by
  induction n with
  | zero => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | succ n ih =>
    have p := duration (pack (tape v n))
    rw [elapsed,instruction]
    omega

theorem strict (v : Word) {m n : Nat} (h : m<n) : elapsed v m<elapsed v n := by
  induction n with
  | zero => omega
  | succ n ih =>
    have p := duration (pack (tape v n))
    rw [elapsed,instruction]
    by_cases l : m<n
    · specialize ih l
      omega
    rw [show m=n by omega]
    omega

theorem ledger (v : Word) (n : Nat) :
    (tape v n).length+2*passed v n=v.length+elapsed v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have k := width (tape v n)
    rw [tape,passed,elapsed]
    omega

theorem step (v : Word) : evolve (pack v) (instruction v).1=pack (rewrite v) :=
  (physical (format v)).symm.trans (packed v).symm

theorem run (v : Word) (n : Nat) : evolve (pack v) (elapsed v n)=pack (tape v n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [elapsed,add,ih,step,tape]

theorem atSite (v : Word) (n : Nat) : place (pack v) (elapsed v n)=passed v n := by
  have g := Strip.width (pack v) (elapsed v n)
  have l := ledger v n
  rw [run] at g
  simp only [pack,List.length_cons] at g
  rw [pack]
  omega

theorem afterFirst (v : Word) (n : Nat) : tape v (n+1)=tape (rewrite v) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg rewrite ih

theorem afterClock (v : Word) (n : Nat) :
    elapsed v (n+1)=(instruction v).1+elapsed (rewrite v) n := by
  induction n with
  | zero => rw [elapsed,elapsed,elapsed,tape,Nat.zero_add,Nat.add_zero]
  | succ n ih =>
    rw [elapsed,ih,afterFirst,elapsed,Nat.add_assoc]

theorem complete (v : Word) (t : Nat) (p : Ready (evolve (pack v) t)) :
    ∃n,elapsed v n=t := by
  induction t using Nat.strongRecOn generalizing v with
  | ind t ih =>
    by_cases z : t=0
    · exact ⟨0,z.symm⟩
    by_cases l : t<(instruction v).1
    · exact False.elim ((first (format v)).2.2 t (by omega) l p)
    have q : 2≤(instruction v).1 := (duration _).1
    have e : t=(instruction v).1+(t-(instruction v).1) := by omega
    rw [e,add,step] at p
    obtain ⟨n,g⟩ := ih (t-(instruction v).1) (by omega) (rewrite v) p
    exact ⟨n+1,by rw [afterClock,g];omega⟩

end Rule30.WriteChain.Strip.Head
