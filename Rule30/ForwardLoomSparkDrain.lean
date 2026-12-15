import Rule30.ForwardLoomSparkSource

/-! Exact first exhaustion date on the boundary m=2n+p.
One complete pass reduces n to its quotient by two and leaves
the remainder in the new starting phase. -/
namespace Rule30.ForwardLoom.Spark.Source

def pop : Nat → Nat
  | 0 => 0
  | n+1 => pop ((n+1)/2)+(n+1)%2
termination_by n => n
decreasing_by omega

theorem popStep (n : Nat) : pop n=pop (n/2)+n%2 := by
  cases n
  · simp
  rw [pop]

theorem popSmall (n : Nat) : pop n≤n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => rw [pop];omega
    | succ n =>
      have := ih ((n+1)/2) (by omega)
      rw [pop];omega

def time (n p : Nat) := 12*n+2*p-4*pop n

theorem duration (n p : Nat) :
    time n p=2*(2*n+p+n)+time (n/2) (n%2) := by
  have := popSmall (n/2)
  unfold time
  rw [popStep n];omega

def bank (n p : Nat) := cfg p (tape (2*n+p) n)

theorem halves (n p : Nat) (h : p<2) :
    atStep (bank n p) (2*(2*n+p+n))=bank (n/2) (n%2) := by
  rw [bank,pass,bank]
  have a : count p true (2*n+p)=2*(n/2)+n%2 := by simp [count,extra];omega
  have b : count (p+(2*n+p)) false n=n/2 := by simp [count,extra];omega
  rw [a,b]
  exact same (by omega) _

theorem shrink (s : State) : s.tape.length≤(CTS.next s).tape.length+1 := by
  cases s with
  | mk phase w =>
    cases w with
    | nil => simp
    | cons b v => cases b <;> simp [CTS.next]

theorem before (s : State) {t : Nat} (l : t<s.tape.length) :
    ¬CTS.halted (atStep s t) := by
  induction t generalizing s with
  | zero =>
    change s.tape≠[]
    intro u
    rw [u,List.length_nil] at l
    omega
  | succ t ih =>
    have := shrink s
    exact ih (CTS.next s) (by omega)

def Stops (s : State) (t : Nat) :=
  CTS.halted (atStep s t) ∧ ∀i<t,¬CTS.halted (atStep s i)

theorem combine {s : State} {t : Nat} (h : Stops (atStep s s.tape.length) t) :
    Stops s (s.tape.length+t) := by
  refine ⟨by rw [add];exact h.1,?_⟩
  intro i l
  by_cases u : i<s.tape.length
  · exact before s u
  rw [show i=s.tape.length+(i-s.tape.length) by omega,add]
  exact h.2 _ (by omega)

theorem drains (n p : Nat) (h : p<2) : Stops (bank n p) (time n p) := by
  induction n using Nat.strongRecOn generalizing p with
  | ind n ih =>
    by_cases z : n=0
    · subst n
      obtain e|e : p=0 ∨ p=1 := by omega
      · rw [e,time,pop]
        exact ⟨rfl,fun _ b => False.elim (Nat.not_lt_zero _ b)⟩
      rw [e,time,pop]
      exact ⟨rfl,fun i b => before (bank 0 1) (show i<2 from b)⟩
    have d : (bank n p).tape.length=2*(2*n+p+n) := length ..
    rw [duration,←d]
    apply combine
    rw [d,halves _ _ h]
    exact ih _ (by omega) _ (by omega)

end Rule30.ForwardLoom.Spark.Source
