import Rule30.DrainCopy

/-! Correctness at all binary pops. The last program slot is silent on
every continuing run. In a stopping run it consumes the final one. -/
namespace Rule30.Drain.Machine
open CTS (next halted)
variable {S A : Type} (m : Machine S A)

def terminal := m.place (m.period-1) [true]
def high (c : CTS.Config m.program) := c.phase.val+1=m.period ∧ c.tape.head?=some true

theorem drain : Safe m.exitWord m.terminal (m.period-1) := by
  have f := m.padding 0 (m.period-1) [true]
  simpa [last,blank,terminal,exitWord] using f

theorem high_terminal : m.high m.terminal := by
  have h := m.period_pos
  simp [high,terminal,place,Nat.mod_eq_of_lt (by omega : m.period-1<m.period)]
  omega

theorem empty : next m.terminal=m.place 0 [] := by
  have h := m.period_pos
  rw [terminal,step,Nat.mod_eq_of_lt (by omega : m.period-1<m.period)]
  have a : m.table (m.period-1)=[] := by
    simp [table,show m.period-1+1=m.period by omega]
  rw [a,show m.period-1+1=m.period by omega]
  simp [place]

theorem sink (n : Nat) : path (m.place 0 []) n=m.place 0 [] := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

variable {m} {s : S} {v : List A}

theorem Stops.final (h : m.Stops s v) : ∃ n>0, Safe (m.input s v) m.terminal n := by
  induction h with
  | @stop s v e =>
    obtain ⟨a,p,f⟩ := m.batch s v
    rw [e,result_last,dest] at f
    exact ⟨_,Nat.add_pos_left p _,f.then m.drain⟩
  | @more s v u e _ ih =>
    obtain ⟨a,p,f⟩ := m.batch s v
    obtain ⟨b,_,g⟩ := ih
    rw [e,result_data,dest] at f
    exact ⟨_,Nat.add_pos_left p _,f.then g⟩

theorem silent (h : ¬m.Stops s v) (n : Nat) : quiet (path (m.input s v) n) := by
  induction n using Nat.strongRecOn generalizing s v with
  | ind n ih =>
    obtain ⟨a,p,f⟩ := m.batch s v
    by_cases b : n<a
    · exact f.earlier _ b
    cases e : m.choose s v with
    | none => exact False.elim (h (.stop e))
    | some u =>
      rw [e,result_data,dest] at f
      rw [show n=a+(n-a) by omega,split,f.final]
      exact ih (n-a) (by omega) fun k => h (.more e k)

theorem exhaustion : Halts next halted (m.input s v) ↔ m.Stops s v := by
  constructor
  · rintro ⟨n,f⟩
    exact Classical.byContradiction fun h => (silent h n).1 f
  intro h
  obtain ⟨n,_,e⟩ := h.final
  refine ⟨n+1,?_⟩
  change halted (path _ _)
  rw [split,e.final]
  change halted (next m.terminal)
  rw [m.empty]
  rfl

theorem pulse : Halts next m.high (m.input s v) ↔ m.Stops s v := by
  constructor
  · rintro ⟨n,f,g⟩
    apply Classical.byContradiction
    intro h
    exact (Nat.ne_of_lt ((silent h n).2.2 g)) f
  intro h
  obtain ⟨n,_,e⟩ := h.final
  exact ⟨n,show m.high (path _ _) from e.final.symm ▸ m.high_terminal⟩

theorem singleton : Halts next (fun c => c.tape=[true]) (m.input s v) ↔ m.Stops s v := by
  constructor
  · rintro ⟨n,f⟩
    exact Classical.byContradiction fun h => (silent h n).2.1 f
  intro h
  obtain ⟨n,_,e⟩ := h.final
  exact ⟨n,show (path _ _).tape=[true] by rw [e.final];rfl⟩

end Rule30.Drain.Machine
