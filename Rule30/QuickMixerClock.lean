import Rule30.QuickMixer

/-!
Every periodic command sequence has a left rail independent of
the input. The construction does not require a small spatial period.
-/
namespace Rule30.Quick.Seven.Mixer
open Decade (Schedule Rail rewind)
open FiniteDriver (Machine joint)

abbrev Tape := Nat → Op
def Wired (p : Tape) (r : Nat → Rail) :=
  ∀ i, r i=rewind (r (i+1)) (p i).schedule 0 54

def engine (f : Schedule) (d : Nat) : Nat → Machine
  | 0 => Machine.identity
  | n+1 => (Sampler.pass (f d)).comp (engine f (d+1) n)

theorem scan (f : Schedule) (d n : Nat) (r : Rail) :
    (engine f d n).run r=rewind r f d n := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih => rw [engine,Machine.combine,Sampler.backward,ih,rewind]

def unit (o : Op) := engine o.schedule 0 54

def cascade (p : Tape) (i : Nat) : Nat → Machine
  | 0 => Machine.identity
  | n+1 => (unit (p i)).comp (cascade p (i+1) n)

theorem layer (p : Tape) (i n : Nat) (r : Rail) :
    (cascade p i (n+1)).run r=(unit (p i)).run ((cascade p (i+1) n).run r) :=
  Machine.combine _ _ _

theorem glue (p : Tape) (i n : Nat) (r : Rail) :
    (cascade p i (n+1)).run r=(cascade p i n).run ((unit (p (i+n))).run r) := by
  induction n generalizing i with
  | zero =>
    rw [layer,Nat.add_zero]
    rfl
  | succ n ih =>
    rw [layer,ih,layer p i n,
      show i+1+n=i+(n+1) by omega]

theorem delayed (p : Tape) (i n : Nat) : (cascade p i (n+1)).delayed :=
  fun _ _ => rfl

private theorem unique (m : Machine) (h : m.delayed) (v : Rail) (e : m.run v=v) :
    m.source=v := by
  have q (n : Nat) : m.history v n=m.feedback n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have z := congrFun e n
      rw [Machine.run,h,ih] at z
      rw [Machine.history,ih,←z]
      rfl
  funext i
  have z := congrFun e i
  rw [Machine.run,h,q] at z
  exact z

def rail (p : Tape) (n i : Nat) := (cascade p i (n+1)).source

theorem wired {p : Tape} {n : Nat} (h : ∀ i, p (i+(n+1))=p i) :
    Wired p (rail p n) := by
  intro i
  have s : (cascade p (i+1) (n+1)).run (rail p n (i+1))=rail p n (i+1) :=
    Machine.fixed _ (delayed _ _ _)
  rw [glue,show i+1+n=i+(n+1) by omega,h] at s
  rw [←scan]
  apply unique _ (delayed _ _ _)
  rw [cascade,Machine.combine]
  change (unit (p i)).run ((cascade p (i+1) n).run
    ((unit (p i)).run (rail p n (i+1))))=_
  rw [s]
  rfl

def transmit (m f : Machine) : Machine where
  state := joint m.state f.state
  out s _ := f.out s.2 (m.out s.1 false)
  next s _ := (m.next s.1 (m.out s.1 false),f.next s.2 (m.out s.1 false))

theorem pipe (m f : Machine) : (transmit m f).source=f.run m.source := by
  have eq (i : Nat) : (transmit m f).feedback i=
      (m.feedback i,f.history m.source i) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Machine.feedback,ih];rfl
  funext i
  rw [Machine.source,eq]
  rfl

def prelude (r : Rail) := rewind r Sampler.rest 0 30
def source (p : Tape) (n : Nat) := transmit (cascade p 0 (n+1)) (engine Sampler.rest 0 30)

theorem periodic (p : Tape) (n : Nat) :
    ∃ a d : Nat, 0<d ∧ a+d≤(source p n).state.count ∧
      ∀ i≥a, prelude (rail p n 0) (i+d)=prelude (rail p n 0) i := by
  have s := (source p n).periodic
  rw [source,pipe,scan] at s
  exact s

end Rule30.Quick.Seven.Mixer
