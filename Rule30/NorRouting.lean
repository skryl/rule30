import Rule30.NorRouter

/-!
The local router certificates hold simultaneously for every stage
of an infinite diagnostic history. In particular both selector
values arise from genuine NOR gates in the ordinary run.
-/
namespace Rule30.NorRouter
open Counter Pulse BlockReturn Writeback
open NorSweep (Gate)
open NorStream (toggle unchanged)
open NorStream.Section

/-- Diagnostic replacements at the instant of the selector result.
The stored bits before replacement are 1,1 and mode i. -/
def replace (x : Row) (i : Nat) (u : Input) :=
  let j := left i
  toggle (toggle (toggle x j (!u.x)) (j+7) (!u.y)) (j+10) (mode i ^^ u.sel)

theorem unchanged_at (x : Row) (i : Nat) : replace x i (natural i) = x := by
  simp [replace,natural,ordinary]

/-- The row just before this stage's selector is produced. -/
def prior (p : Program) : Nat → Row
  | 0 => cell one (before 0)
  | i+1 => cell (replace (cell (prior p i) 1) i (p i)) (span (mode i)-1)

/-- Stage i at the tick when its selector is available. -/
def state (p : Program) (i : Nat) :=
  replace (cell (prior p i) 1) i (p i)

theorem prior_actual (i : Nat) : prior natural i = cell one (before i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [prior,unchanged_at,ih,← step_rows,← step_rows,spacing,← Nat.add_assoc]
    rfl

theorem actual (i : Nat) : state natural i = cell one (time i) := by
  rw [state,unchanged_at,prior_actual,← step_rows]
  rfl

theorem next_state (p : Program) (i : Nat) :
    state p (i+1) = replace (cell (state p i) (span (mode i))) (i+1) (p (i+1)) := by
  have pos := span_pos (mode i)
  rw [state,prior,← step_rows,show span (mode i)-1+1=span (mode i) by omega]
  rfl

private theorem installed {x : Row} {i : Nat}
    (h : Covers 1607 x (before i) (Window.entry (mode i))) (u : Input) :
    Covers 1607 (replace (cell x 1) i u) (time i) (Window.load (mode i) u) := by
  have eq : left i+2*(before i+1:Nat) = (origin (mode i):Int) := by unfold left time;omega
  have a := h.step.toggle (left i) (origin (mode i)) (!u.x) eq
  have b := a.toggle (left i+7) (origin (mode i)+7) (!u.y) (by omega)
  exact b.toggle _ _ _ (by omega)

theorem invariant (p : Program) (i : Nat) :
    Covers 1607 (prior p i) (before i) (Window.entry (mode i)) := by
  induction i with
  | zero => exact begins _ _
  | succ i ih =>
    have h := (installed ih (p i)).after (span (mode i)-1)
    rw [← spacing] at h
    rw [next_mode]
    exact h.reword (Window.reset _ _)

theorem prepared (p : Program) (i : Nat) :
    Covers 1607 (state p i) (time i) (Window.load (mode i) (p i)) :=
  installed (invariant _ _) _

theorem bound (b : Bool) : origin b ≤ 1588 := by cases b <;> decide

/-- Whatever the previous choices, the just-computed selector
is the physical output of NOR(!mode i, 0). -/
theorem produces (p : Program) (i : Nat) :
    Gate (prior p i) (left i+11) (!mode i) false ∧
      cell (prior p i) 1 (left i+10) = mode i := by
  have h := invariant p i
  have := bound (mode i)
  obtain ⟨u,v,w⟩ := Window.selector (mode i)
  have g : Gate (prior p i) (left i+11) (!mode i) false := by
    constructor
    · exact (h.at_bit _ (origin (mode i)+8) (by unfold left time;omega) (by omega)).trans u
    · exact (h.at_bit _ (origin (mode i)+9) (by unfold left time;omega) (by omega)).trans v
    exact (h.at_bit _ (origin (mode i)+10) (by unfold left time;omega) (by omega)).trans w
  refine ⟨g,?_⟩
  rw [show left i+10=left i+11-1 by omega,g.result]
  simp [NorSweep.nor]

theorem raw (p : Program) (i : Nat) :
    state p i (left i) = (p i).x ∧
    state p i (left i+7) = (p i).y ∧
    state p i (left i+10) = (p i).sel := by
  have h := prepared p i
  have := bound (mode i)
  obtain ⟨x,y,s⟩ := Window.fields (mode i) (p i)
  exact ⟨(h.at_bit _ _ (by unfold left;omega) (by omega)).trans x,
    (h.at_bit _ _ (by unfold left;omega) (by omega)).trans y,
    (h.at_bit _ _ (by unfold left;omega) (by omega)).trans s⟩

theorem raw_before (p : Program) (i : Nat) :
    cell (prior p i) 1 (left i) = true ∧
    cell (prior p i) 1 (left i+7) = true ∧
    cell (prior p i) 1 (left i+10) = mode i := by
  have h := installed (invariant p i) (natural i)
  rw [unchanged_at] at h
  have := bound (mode i)
  obtain ⟨x,y,s⟩ := Window.fields (mode i) (natural i)
  exact ⟨(h.at_bit _ (origin (mode i)+2*0+0) (by unfold left;omega) (by omega)).trans x,
    (h.at_bit _ (origin (mode i)+2*0+7) (by unfold left;omega) (by omega)).trans y,
    (h.at_bit _ (origin (mode i)+2*0+10) (by unfold left;omega) (by omega)).trans s⟩

/-- Five ticks after selection, the right NOR reads y XOR s.
Seven ticks after selection, the left NOR reads x XOR (NOT s).
The two inputs need not agree. Exactly one raw command is toggled. -/
theorem routed (p : Program) (i : Nat) :
    Gate (cell (state p i) 5) (left i+7) (p i).high false ∧
    Gate (cell (state p i) 7) (left i) (p i).low false := by
  have y := (prepared p i).after 5
  have x := (prepared p i).after 7
  have := bound (mode i)
  obtain ⟨a,b,c,d,e,f⟩ := Window.readers (mode i) (p i)
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
  · exact (y.at_bit _ (origin (mode i)+2*5+6) (by unfold left;omega) (by omega)).trans a
  · exact (y.at_bit _ (origin (mode i)+2*5+7) (by unfold left;omega) (by omega)).trans b
  · exact (y.at_bit _ (origin (mode i)+2*5+8) (by unfold left;omega) (by omega)).trans c
  · exact (x.at_bit _ (origin (mode i)+13) (by unfold left;omega) (by omega)).trans d
  · exact (x.at_bit _ (origin (mode i)+2*7+0) (by unfold left;omega) (by omega)).trans e
  exact (x.at_bit _ (origin (mode i)+2*7+1) (by unfold left;omega) (by omega)).trans f

/-- On the unedited one-site orbit, selection alternates between
the two targets. Each new pair starts with the two raw commands 11. -/
theorem autonomous (i : Nat) :
    Gate (cell one (before i)) (left i+11) (!mode i) false ∧
    cell one (time i) (left i) = true ∧
    cell one (time i) (left i+7) = true ∧
    cell one (time i) (left i+10) = mode i ∧
    Gate (cell one (time i+5)) (left i+7) (!mode i) false ∧
    Gate (cell one (time i+7)) (left i) (mode i) false := by
  have g := (produces natural i).1
  rw [prior_actual] at g
  obtain ⟨x,y,s⟩ := raw natural i
  obtain ⟨a,b⟩ := routed natural i
  rw [actual] at x y s
  rw [actual,← step_rows] at a b
  exact ⟨g,x,y,s,by simpa [natural,ordinary,Input.high] using a,
    by simpa [natural,ordinary,Input.low] using b⟩

end Rule30.NorRouter
