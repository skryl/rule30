import Rule30.QuickIslandsRingMarks

/-! Every true symbol replaces itself. Only all-zero inputs,
including the literal empty tape, can exhaust the queue. -/
namespace Rule30.Quick.Islands.Ring.Tag

theorem mass_add (x y : Tape) : mass (x++y)=mass x+mass y := by
  induction x with
  | nil => rw [List.nil_append,mass,Nat.zero_add]
  | cons b x ih =>
    rw [List.cons_append,mass,mass,ih]
    omega

theorem mass_rule (p : Nat) : mass (rules p)=1 := by
  unfold rules
  split <;> rfl

theorem conserved (x : Cfg) : mass (CTS.next x).tape=mass x.tape := by
  obtain ⟨p,w⟩ := x
  cases w with
  | nil => rfl
  | cons b w =>
    cases b
    · rfl
    change mass (w++rules p.val)=_
    rw [mass_add,mass_rule]
    rfl

theorem count (w : Tape) (j : Nat) : mass (source w j).tape=mass w := by
  induction j with
  | zero => rfl
  | succ j ih => rw [more,conserved,ih]

theorem productive {w : Tape} (a : 0<mass w) (j : Nat) : ¬CTS.halted (source w j) := by
  intro e
  have h := count w j
  rw [show (source w j).tape=[] from e,mass] at h
  omega

theorem zero_payload {w : Tape} (a : mass w=0) : payload w=[] := by
  have h (p : Nat) (y : Tape) (e : mass y=0) : generated p y=[] := by
    induction y generalizing p with
    | nil => rfl
    | cons b y ih =>
      cases b
      · exact ih (p+1) e
      simp [mass] at e
  exact h _ _ a

theorem exhausted (w : Tape) :
    (∃ j,CTS.halted (source w j)) ↔ mass w=0 := by
  constructor
  · rintro ⟨j,h⟩
    have g := count w j
    rw [show (source w j).tape=[] from h,mass] at g
    exact g.symm
  intro z
  exact ⟨w.length,by rw [write_all,zero_payload z];rfl⟩

theorem positive {w : Tape} {i : Nat} (b : bit w i=true) : 0<mass w := by
  induction w generalizing i with
  | nil => simp [bit] at b
  | cons a w ih =>
    rw [mass]
    cases i with
    | zero =>
      change a=true at b
      rw [b,if_pos rfl];omega
    | succ i =>
      have q := ih (i:=i) (by simpa [bit] using b)
      omega

end Rule30.Quick.Islands.Ring.Tag
