import Rule30.TrackSpoolSwitchRun

/-! Two nested selections. A low bit chooses a singleton or
a half-payload. Its resulting length determines whether the
next selection crosses this lane with its parity reversed.
All four possibilities at a lane fit in a two-bit state. -/
namespace Rule30.TrackSpool.Quad
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Switch (piece text)
set_option Elab.async false
set_option maxHeartbeats 1800000

structure Q where
  lo : Bool
  hi : Bool
  deriving DecidableEq, Repr

def initial (p : Bool) : Q := ⟨p,p⟩
def rotate (q : Q) : Q := ⟨!q.lo,q.hi ^^ q.lo⟩
def flip (a b : Bool) (q : Q) : Q := ⟨q.lo,q.hi ^^ (if q.lo then b else a)⟩
def change (P : Word) (p a : Bool) := decide ((piece P p a true).length%2≠0)
def step (P : Word) (p : Bool) (q : Q) (b : Bool) :=
  if b then flip (change P p false) (change P p true) q else rotate q
def sweep (P : Word) (p : Bool) (q : Q) : Word → Q
  | [] => q
  | b::bs => sweep P p (step P p q b) bs

/-- The second walk starts at the terminal low bit f.
The prefix changes it by lo XOR hi. -/
def incoming (f : Bool) (q : Q) := f ^^ q.lo ^^ q.hi
def later (P : Word) (p f : Bool) (q : Q) (b : Bool) :=
  ((Track.machine P).walk f (incoming f q) (piece P p q.lo b)).2
def chunk (P : Word) (p f u : Bool) (q : Q) (b : Bool) :=
  if u then later P p f q b else piece P p q.lo b
def line (P : Word) (p f u : Bool) (q : Q) : Word → Word
  | [] => []
  | b::bs => chunk P p f u q b ++ line P p f u (step P p q b) bs

variable {P w : Word} {h t : Nat}

theorem low (P : Word) (p : Bool) (q : Q) (b : Bool) :
    (step P p q b).lo=Cross.next q.lo b := by cases b <;> rfl

theorem first (P : Word) (p f : Bool) (q : Q) (v : Word) :
    (sweep P p q v).lo=Switch.finish q.lo v ∧
    line P p f false q v=Switch.writes P p q.lo v := by
  induction v generalizing q with
  | nil => exact ⟨rfl,rfl⟩
  | cons b bs ih =>
    obtain ⟨a,g⟩ := ih (step P p q b)
    rw [sweep,line,a,g,low];exact ⟨rfl,rfl⟩

theorem transmit (P : Word) (p f : Bool) (q : Q) (b : Bool) :
    (Track.machine P).walk f (incoming f q) (piece P p q.lo b)=
      (incoming f (step P p q b),later P p f q b) := by
  refine Prod.ext ?_ rfl
  rw [Switch.carry]
  rcases q with ⟨a,h⟩
  cases b
  · cases a <;> cases h <;> cases f <;> rfl
  cases a <;>
    simp only [step,flip,incoming,change,↓reduceIte,Bool.false_eq_true]
  all_goals
    split <;> rename_i e <;> simp [e] <;> cases h <;> cases f <;> rfl

theorem second (P : Word) (p f : Bool) (q : Q) (v : Word) :
    (Track.machine P).walk f (incoming f q) (Switch.writes P p q.lo v)=
      (incoming f (sweep P p q v),line P p f true q v) := by
  induction v generalizing q with
  | nil => rfl
  | cons b bs ih =>
    rw [Switch.writes,Weave.Machine.append,transmit]
    dsimp only
    rw [←low P p q b,ih];rfl

def cursor (q : Q) (u : Bool) := if u then q.hi else q.lo

theorem turns (e : P.length%2=0) (l : w.length=Switch.full h t) (u : Bool) :
    let p := Switch.phase t
    let q := initial p
    let v := Switch.select h t w
    let r := sweep P p q v
    Switch.round P w (h+3+u.toNat)=(cursor r u,line P p r.lo u q v) := by
  intro p q v r
  obtain ⟨a,g⟩ := first P p r.lo q v
  change r.lo=Switch.finish p v at a
  cases u
  · rw [Bool.toNat_false,Nat.add_zero,Switch.after e l,g]
    exact Prod.ext a.symm rfl
  rw [Bool.toNat_true]
  change (Track.machine P).turn (Switch.round P w (h+3))=_
  have b : incoming r.lo q=r.lo := by
    change incoming r.lo (initial p)=r.lo
    cases p <;> cases r.lo <;> rfl
  have c : incoming r.lo r=r.hi := by
    simp [incoming]
  have d := second P p r.lo q v
  rw [b,c] at d
  rw [Switch.after e l,←a];exact d

end Rule30.TrackSpool.Quad
