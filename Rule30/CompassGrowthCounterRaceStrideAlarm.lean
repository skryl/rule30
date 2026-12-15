import Rule30.CompassGrowthCounterRaceStrideColumn

/-!
A phase-independent finite-state observer on just site 7.
Keep an eleven-bit delay line. Its XOR with the next sample
is the only input to this controller.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Stride

inductive Stage where
  | seek | look | judge
  | due (left : Fin 11)
  | skip (left : Fin 17)
  | listen | spent
  deriving DecidableEq,Repr

def feed : Stage → Bool → Stage
  | .seek,b => if b then .look else .seek
  | .look,_ => .judge
  | .judge,b => if b then .due 10 else .skip 16
  | .due d,_ => if d.val=0 then .spent else .due ⟨d.val-1,by omega⟩
  | .skip d,_ => if d.val=0 then .listen else .skip ⟨d.val-1,by omega⟩
  | .listen,b => if b then .spent else .listen
  | .spent,_ => .spent

def output : Stage → Bool → Bool
  | .due d,_ => decide (d.val=0)
  | .listen,b => b
  | _,_ => false

def delta (r : Nat → Row) (i : Nat) := r (i+11) 7 ^^ r i 7

def mode (r : Nat → Row) : Nat → Stage
  | 0 => .seek
  | i+1 => feed (mode r i) (delta r i)

def pulse (r : Nat → Row) (i : Nat) := output (mode r i) (delta r i)=true
def reports (r : Nat → Row) (t : Nat) := ∃i,t=i+11 ∧ pulse r i

variable {r : Nat → Row} {a i n t : Nat}

theorem mismatch : delta r i=true ↔ disagrees r 7 i := by
  unfold delta disagrees
  cases r (i+11) 7 <;> cases r i 7 <;> decide

theorem stable_bit (h : ¬disagrees r 7 i) : delta r i=false :=
  Bool.eq_false_iff.mpr (fun g => h (mismatch.mp g))

theorem firstBreak.waiting (h : firstBreak r a) (l : i≤a) : mode r i=.seek := by
  induction i with
  | zero => rfl
  | succ i ih => rw [mode,ih (by omega),stable_bit (h.2 i l)];rfl

theorem firstBreak.look (h : firstBreak r a) : mode r (a+1)=.look := by
  rw [mode,h.waiting (Nat.le_refl _),mismatch.mpr h.1]
  rfl

theorem firstBreak.judge (h : firstBreak r a) : mode r (a+2)=.judge := by
  rw [mode,h.look]
  rfl

theorem firstBreak.early (h : firstBreak r a) (l : i<a+3) : ¬pulse r i := by
  unfold pulse
  rcases show i≤a ∨ i=a+1 ∨ i=a+2 by omega with e|rfl|rfl
  · rw [h.waiting e];simp [output]
  · rw [h.look];simp [output]
  rw [h.judge];simp [output]

theorem Hot.due (h : Hot r a) (l : n≤10) :
    mode r (a+3+n)=.due ⟨10-n,by omega⟩ := by
  induction n with
  | zero => rw [Nat.add_zero,mode,h.1.judge,mismatch.mpr h.2];rfl
  | succ n ih =>
    rw [←Nat.add_assoc,mode,ih (by omega)]
    dsimp [feed]
    rw [if_neg (by omega)]
    congr 2

theorem Cold.skip (h : Cold r a) (l : n≤16) :
    mode r (a+3+n)=.skip ⟨16-n,by omega⟩ := by
  induction n with
  | zero => rw [Nat.add_zero,mode,h.1.judge,stable_bit h.2];rfl
  | succ n ih =>
    rw [←Nat.add_assoc,mode,ih (by omega)]
    dsimp [feed]
    rw [if_neg (by omega)]
    congr 2

theorem Cold.early (h : Cold r a) (l : i<a+20) : ¬pulse r i := by
  by_cases e : i<a+3
  · exact h.1.early e
  rw [pulse,show i=a+3+(i-(a+3)) by omega,h.skip (by omega)]
  simp [output]

theorem Cold.armed (h : Cold r a) : mode r (a+20)=.listen := by
  rw [show a+20=a+3+16+1 by omega,mode,h.skip (n:=16) (by decide)]
  rfl

theorem past (h : mode r a=.spent) (l : a≤i) : ¬pulse r i := by
  have g : mode r i=.spent := by
    induction l with
    | refl => exact h
    | step _ ih => rw [mode,ih];rfl
  rw [pulse,g]
  simp [output]

theorem Hot.only (h : Hot r a) : pulse r i ↔ i=a+13 := by
  by_cases b : i<a+3
  · exact iff_of_false (h.1.early b) (by omega)
  by_cases l : i≤a+13
  · rw [pulse,show i=a+3+(i-(a+3)) by omega,h.due (by omega)]
    simp [output]
    omega
  have g : mode r (a+14)=.spent := by
    rw [show a+14=a+3+10+1 by omega,mode,h.due (n:=10) (by decide)]
    rfl
  exact iff_of_false (past g (by omega)) (by omega)

theorem Hot.report (h : Hot r a) : reports r t ↔ t=a+24 := by
  constructor
  · rintro ⟨i,rfl,g⟩
    rw [h.only] at g
    omega
  exact fun e => ⟨a+13,by omega,h.only.mpr rfl⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Stride
