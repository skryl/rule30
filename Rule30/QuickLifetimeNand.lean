import Rule30.QuickLifetimeSwitch

/-!
At any cue, site 8 holds the current accumulator bit. A single
replacement at that same site supplies the second operand. The
very next cue holds their NAND, with a delay distinguishing the
four ordered input pairs. The intervening dynamics is Rule 30.
-/
namespace Rule30.Quick.Seven.Life

def latency (x b : Bool) := delay (!x) b
def Port (u : Row) := ∃ v, Node v u
def NextCue (u : Row) (t : Nat) :=
  0<t ∧ Cue (run u t) ∧ ∀ j, 0<j → j<t → ¬Cue (run u j)

variable {u : Row} {t : Nat}

theorem unique {s : Nat} (h : NextCue u t) (a : NextCue u s) : t=s := by
  have x : ¬t<s := fun e => a.2.2 _ h.1 e h.2.1
  have y : ¬s<t := fun e => h.2.2 _ a.1 e a.2.1
  omega

theorem delays : ∀ x b : Bool, 3≤latency x b ∧ latency x b≤27 := by decide

theorem distinguish : ∀ x b y c : Bool, latency x b=latency y c ↔ x=y ∧ b=c := by
  decide

theorem identified (h : Port u) : Cue u ∧ Node (!(u 8)) u := by
  obtain ⟨v,p⟩ := h
  have d := marked p
  rw [d.2,Bool.not_not]
  exact ⟨d.1,p⟩

theorem gate (h : Port u) (b : Bool) :
    let t := latency (u 8) b
    let z := write u b
    NextCue z t ∧ Port (run z t) ∧ run z t 8=Quick.nand (u 8) b := by
  obtain ⟨s,p⟩ := dispatch (identified h).2 b
  have a := marked s
  have gt := (delays (u 8) b).1
  refine ⟨⟨Nat.lt_of_lt_of_le (by decide) gt,a.1,p⟩,⟨_,s⟩,a.2.trans ?_⟩
  simp [target,Quick.nand]

theorem exact_gate (h : Port u) (b : Bool) (a : NextCue (write u b) t) :
    t=latency (u 8) b ∧ Port (run (write u b) t) ∧
    run (write u b) t 8=Quick.nand (u 8) b := by
  have p := gate h b
  rw [unique a p.1]
  exact ⟨rfl,p.2⟩

theorem natural (h : Port u) :
    let t := latency (u 8) (u 8)
    NextCue u t ∧ Port (run u t) ∧ run u t 8=(!(u 8)) := by
  have p := gate h (u 8)
  simp only [unchanged,Quick.nand,Bool.and_self] at p
  exact p

/-- The external control, if used, sees only the count and the bit. -/
abbrev Policy := Nat → Bool → Bool

def accumulator (f : Policy) (x : Bool) : Nat → Bool
  | 0 => x
  | k+1 =>
    let y := accumulator f x k
    Quick.nand y (f k y)

def timeAt (f : Policy) (x : Bool) : Nat → Nat
  | 0 => 0
  | k+1 =>
    let y := accumulator f x k
    timeAt f x k + latency y (f k y)

def visit (f : Policy) (u : Row) : Nat → Row
  | 0 => u
  | k+1 =>
    let z := visit f u k
    let b := f k (z 8)
    run (write z b) (latency (z 8) b)

theorem scanned (h : Port u) (f : Policy) (k : Nat) :
    Port (visit f u k) ∧ visit f u k 8=accumulator f (u 8) k := by
  induction k with
  | zero => exact ⟨h,rfl⟩
  | succ k ih =>
    have q := (gate ih.1 (f k (visit f u k 8))).2
    refine ⟨q.1,q.2.trans ?_⟩
    rw [accumulator,ih.2]

theorem commands (h : Port u) (f : Policy) (k : Nat) :
    let z := visit f u k
    let y := z 8
    let b := f k y
    let t := timeAt f (u 8) (k+1)-timeAt f (u 8) k
    Cue z ∧ y=accumulator f (u 8) k ∧ t=latency y b ∧
    NextCue (write z b) t ∧ visit f u (k+1)=run (write z b) t ∧
    visit f u (k+1) 8=Quick.nand y b := by
  have p := scanned h f k
  have q := gate p.1 (f k (visit f u k 8))
  dsimp only
  rw [timeAt,Nat.add_sub_cancel_left,←p.2]
  exact ⟨(identified p.1).1,rfl,rfl,q.1,rfl,q.2.2⟩

theorem span (f : Policy) (x : Bool) (k : Nat) : 3*k≤timeAt f x k ∧ timeAt f x k≤27*k := by
  induction k with
  | zero => simp [timeAt]
  | succ k ih =>
    have q := delays (accumulator f x k) (f k (accumulator f x k))
    rw [timeAt]
    omega

/-- A feedback policy that leaves every row unchanged. -/
def idle : Policy := fun _ x => x

theorem unedited (h : Port u) (k : Nat) : visit idle u k=run u (timeAt idle (u 8) k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e := (scanned h idle k).2
    rw [visit,timeAt,←e,run_add]
    simp only [idle,unchanged]
    rw [ih]

end Rule30.Quick.Seven.Life
