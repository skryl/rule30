import Rule30.CompassGrowthCounterRaceMarchPulse

/-!
One reader and a blind finite-state walker. The walker takes
one westward step per three ticks. Only while co-located may
the reader start it or ask it for a pause of 22 ticks.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.March

inductive Mode where
  | idle
  | going (phase : Fin 3)
  | waiting (left : Fin 23)
  deriving DecidableEq, Repr

structure Point where
  site : Int
  mode : Mode
  deriving DecidableEq, Repr

structure Place where
  reader : Int
  scout : Point
  deriving DecidableEq, Repr

inductive Motion where | hold | east | west
  deriving DecidableEq, Repr

inductive Command where | none | start | rest
  deriving DecidableEq, Repr

def waited (n : Nat) := if n=0 then Mode.going 0 else .waiting ⟨min 22 n,by omega⟩

def walk (w : Point) : Point :=
  match w.mode with
  | .idle => w
  | .going r => ⟨if r.val=0 then w.site-1 else w.site,.going ⟨(r.val+1)%3,by omega⟩⟩
  | .waiting r => ⟨w.site,waited (r.val-1)⟩

def address (a : Motion) (p : Int) (t : Nat) : Int :=
  match a with
  | .hold => p
  | .east => p+↑t
  | .west => p-↑t

def prepare (f : Place) (c : Command) : Place :=
  if f.reader=f.scout.site then
    match c with
    | .none => f
    | .start => ⟨f.reader,⟨f.reader,.going 0⟩⟩
    | .rest => ⟨f.reader,⟨f.reader,waited 22⟩⟩
  else f

def motion (a : Motion) (f : Place) : Place :=
  ⟨address a f.reader 1,walk f.scout⟩

def steps (a : Motion) (f : Place) : Nat → Place
  | 0 => f
  | k+1 => motion a (steps a f k)

def dock : Place := ⟨0,⟨0,.idle⟩⟩
def ceil3 (t : Nat) := (t+2)/3
def travel (d t : Nat) : Point := ⟨-↑d-↑(ceil3 t),.going ⟨t%3,by omega⟩⟩
def waiting (d n t : Nat) : Point :=
  if t<n then ⟨-↑d,waited (n-t)⟩ else travel d (t-n)

theorem local_only (f : Place) (c : Command) (h : f.reader≠f.scout.site) :
    prepare f c=f := by unfold prepare;rw [if_neg h]

theorem unchanged (f : Place) : prepare f .none=f := by unfold prepare;split <;> rfl

theorem speed (f : Place) (a : Motion) (c : Command) :
    let g := motion a (prepare f c)
    f.reader-1≤g.reader ∧ g.reader≤f.reader+1 ∧
    f.scout.site-1≤g.scout.site ∧ g.scout.site≤f.scout.site := by
  have g : (prepare f c).reader=f.reader ∧ (prepare f c).scout.site=f.scout.site := by
    cases c <;> unfold prepare <;> split <;> simp_all
  have u (w : Point) : w.site-1≤(walk w).site ∧ (walk w).site≤w.site := by
    unfold walk
    cases w.mode <;> dsimp <;> try split <;> omega
    all_goals omega
  have v := u (prepare f c).scout
  cases a <;> dsimp [motion,address] <;> omega

theorem add (a : Motion) (f : Place) (k u : Nat) :
    steps a f (k+u)=steps a (steps a f k) u := by
  induction u with
  | zero => rfl
  | succ u ih => rw [←Nat.add_assoc,steps,steps,ih]

theorem parked (k : Nat) : steps .hold dock k=dock := by
  induction k with
  | zero => rfl
  | succ k ih => rw [steps,ih];rfl

theorem gait (d t : Nat) : walk (travel d t)=travel d (t+1) := by
  dsimp [walk,travel]
  simp only [show (t%3+1)%3=(t+1)%3 by omega]
  split <;> congr 1 <;> unfold ceil3 <;> omega

theorem delayed (d n t : Nat) (h : n≤22) : walk (waiting d n t)=waiting d n (t+1) := by
  unfold waiting
  by_cases b : t<n
  · rw [if_pos b]
    by_cases q : t+1<n
    · rw [if_pos q,waited,if_neg (by omega)]
      simp only [Nat.min_eq_right (show n-t≤22 by omega)]
      change Point.mk _ (waited (n-t-1))=_
      rw [show n-t-1=n-(t+1) by omega]
    rw [if_neg q,show n-t=1 by omega,show t+1-n=0 by omega]
    simp [walk,waited,travel,ceil3];decide
  rw [if_neg b,if_neg (by omega),gait,show t-n+1=t+1-n by omega]

theorem progress (a : Motion) (p : Int) (d t k : Nat) :
    steps a ⟨p,travel d t⟩ k=⟨address a p k,travel d (t+k)⟩ := by
  induction k with
  | zero => cases a <;> simp [steps,address]
  | succ k ih =>
    rw [steps,ih,motion]
    dsimp only
    rw [gait,←Nat.add_assoc]
    cases a <;> dsimp [address] <;> congr 1 <;> omega

theorem progressWait (a : Motion) (p : Int) (d n t k : Nat) (h : n≤22) :
    steps a ⟨p,waiting d n t⟩ k=⟨address a p k,waiting d n (t+k)⟩ := by
  induction k with
  | zero => cases a <;> simp [steps,address]
  | succ k ih =>
    rw [steps,ih,motion]
    dsimp only
    rw [delayed _ _ _ h,←Nat.add_assoc]
    cases a <;> dsimp [address] <;> congr 1 <;> omega

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.March
