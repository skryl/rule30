import Rule30.ForwardQuarterReport

/-!
Start with the lowest marker. The answer at a stage is the literal
source of the following stage. On the subsequent stage's k-th
operation this answer is the one from operation 2k of the preceding
stage. That subsequence changes every time. Each stage also runs
on all of its intervening visits.
-/
namespace Rule30.ForwardQuarter
open RingScan

def emitted (s : Nat → Nat) (x : Tape) : Nat → Nat
  | 0 => 0
  | i+1 => (clock x (period i) (s (i+1)) (emitted s x i+2)).finish

def plan (s : Nat → Nat) (x : Tape) (i : Nat) :=
  clock x (period i) (s (i+1)) (emitted s x i+2)

def digit (s : Nat → Nat) (x : Tape) (i : Nat) :=
  fromBit x (s i) (emitted s x i)

def command (s : Nat → Nat) (x : Tape) (i : Nat) :=
  issue x (s (i+1)) (plan s x i)

variable {x : Tape} {s : Nat → Nat} {i j p u : Nat}

theorem arrival (s : Nat → Nat) (x : Tape) (i : Nat) :
    emitted s x (i+1)=(plan s x i).finish := rfl

theorem answer (s : Nat → Nat) (x : Tape) (i : Nat) :
    digit s x (i+1)=written x (s (i+1)) (plan s x i) := rfl

theorem Scale.stage (h : Scale s x) (i : Nat) :
    Stage x (period i) (s i) (s (i+1)) (emitted s x i) (plan s x i) :=
  ⟨h i,h.high i,rfl⟩

theorem Scale.chronology (h : Scale s x) (i : Nat) :
    let d := plan s x i
    emitted s x i+2≤d.load ∧ d.load≤d.read ∧ d.read<d.finish ∧
    d.finish≤d.load+3 ∧ d.finish+2<d.load+period i ∧
    d.finish≤emitted s x i+period i+6 := by
  have v := (h.stage i).burst
  have := v.order
  have := v.duration
  have := v.endTime
  have := positive i
  dsimp only
  omega

theorem Scale.late (h : Scale s x) (i : Nat) : 3*i≤emitted s x i := by
  induction i with
  | zero => simp [emitted]
  | succ i ih =>
    have := h.chronology i
    rw [arrival]
    omega

theorem multiple (e : i≤j) : period j=period i*2^(j-i) := by
  unfold period
  rw [←Nat.pow_add,Nat.add_assoc,Nat.add_sub_of_le e]

theorem rotation (h : Point x (p+p) u) (b k : Nat) :
    clock (steps x (p*k)) p u b=clock x p u b := by
  induction k with
  | zero => rw [Nat.mul_zero,steps]
  | succ k ih => rw [Nat.mul_succ,steps_add,fixed (h.shift _),ih]

theorem Scale.emitted_same (h : Scale s x) (e : i≤j) :
    emitted s (steps x (period j)) i=emitted s x i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [emitted,emitted,ih (by omega),multiple (show i≤j by omega),rotation (h.high i)]

theorem Scale.plan_same (h : Scale s x) (e : i≤j) :
    plan s (steps x (period j)) i=plan s x i := by
  rw [plan,plan,h.emitted_same e,multiple e,rotation (h.high i)]

theorem Scale.digit_step (h : Scale s x) (i : Nat) :
    digit s (steps x (period i)) i=(!digit s x i) := by
  rw [digit,h.emitted_same (Nat.le_refl _)]
  exact (h.stage i).source_step

theorem Scale.earlier_digit (h : Scale s x) (e : i<j) :
    digit s (steps x (period j)) i=digit s x i := by
  rw [digit,h.emitted_same (Nat.le_of_lt e)]
  exact (h j).low _ (h.order e)

theorem Scale.command_step (h : Scale s x) (i : Nat) :
    command s (steps x (period i)) i=(!command s x i) := by
  rw [command,h.plan_same (Nat.le_refl _)]
  exact (h.stage i).alternate

theorem Scale.earlier_command (h : Scale s x) (e : i<j) :
    command s (steps x (period j)) i=command s x i := by
  rw [command,command,h.plan_same (Nat.le_of_lt e)]
  unfold issue loaded written
  by_cases q : i+1=j
  · subst j
    rw [(h _).flip,(h _).flip,Bool.not_xor,Bool.xor_not,Bool.not_not]
  have g := h.order (show i+1<j by omega)
  rw [(h j).low _ g,(h j).low _ g]

theorem Scale.lap (h : Scale s x) (i k : Nat) :
    emitted s (visit x (period i) k) i=emitted s x i ∧
    plan s (visit x (period i) k) i=plan s x i := by
  induction k with
  | zero => rw [visit,Nat.mul_zero,steps];exact ⟨rfl,rfl⟩
  | succ k ih =>
    have z : Scale s (visit x (period i) k) := h.shift _
    rw [visit_next,z.emitted_same (Nat.le_refl _),z.plan_same (Nat.le_refl _)]
    exact ih

theorem Scale.handoff (h : Scale s x) (i k : Nat) :
    let w := visit x (period i) (2*k)
    let y := visit x (period (i+1)) k
    let z := visit x (period (i+1)) (k+1)
    let b := emitted s x (i+1)
    let r := s (i+1)
    let d := plan s x i
    written w r d=fromBit y r b ∧
    fromBit z r b=(!written w r d) ∧
    command s y (i+1)=(written w r d ^^
      code x r (s (i+2)) b (plan s x (i+1))) := by
  let y := visit x (period (i+1)) k
  have a : visit x (period i) (2*k)=y := by
    unfold y visit
    rw [double,←Nat.mul_two,←Nat.mul_assoc]
  have z := h.stage (i+1)
  have f := (z.stable k).2.1
  have q := (z.repeat k).source_step
  dsimp only
  rw [a,visit_next,q,command,(h.lap _ k).2,←f]
  refine ⟨rfl,rfl,?_⟩
  change issue y _ _=(fromBit y _ _ ^^ code y _ _ _ _)
  exact (show ∀ q a : Bool, q=(a ^^ (a ^^ q)) by decide) _ _

end Rule30.ForwardQuarter
