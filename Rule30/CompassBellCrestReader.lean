import Rule30.CompassBellCrestTurns

/-!
One pass over the moving rows. Addresses point at the head and
the next write. Either wait for a clearance, or compare the cells
with a single saved snapshot. Repeats count hits, never ticks.
No tape reconstruction or source iterator enters the transition.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan
open Pulse (Word)
open Plan (Target)
open Ruler (frame)
open Port (master)

inductive Test where
  | align (a : Nat)
  | equal (a : Nat) (saved : Photo)

def Test.check (d : Word) (x : Row) : Test → Bool
  | .align a => clear d a x
  | .equal a saved => decide (photo d a x=saved)

structure Job where
  slot : Nat
  rear : Nat
  test : Test
  more : Nat
  again : Option (Nat × Nat)

def prepare (B : Nat) (p : Target) (j n : Nat) (b : Bool) : Job :=
  let a := B+(j+1)
  let v := emit p j b
  if n=j then ⟨j+1,j+1,.align a,0,none⟩
  else if n=j+1 then ⟨j+1,n+v.length,.align a,body p n v,none⟩
  else ⟨j+1,n+v.length,.align a,0,
    match turns p n v with
    | 0 => none
    | q+1 => some (B+n-1,q)⟩

def Job.peek (c : Job) (d : Word) (x : Row) : Option (Nat × Nat) :=
  if c.test.check d x && c.more == 0 && c.again.isNone then some (c.slot,c.rear)
  else none

def Job.advance (c : Job) (B : Nat) (d : Word) (p : Target) (x : Row) : Job :=
  if c.test.check d x then
    match c.more,c.again with
    | q+1,_ => {c with more := q}
    | 0,some (a,q) => ⟨c.slot,c.rear,.equal a (photo d a x),q,none⟩
    | 0,none => prepare B p c.slot c.rear (x 11)
  else c

def startJob (B : Nat) (d : Word) (p : Target) (w : Word) : Job :=
  let a := rank B 0 w
  ⟨0,w.length,.equal a (photo d a (frame (master d) (date B p 0 w))),0,none⟩

structure Reader where
  scale : Nat
  data : Word
  table : Target
  input : Word
  x : Row

namespace Reader
variable (r : Reader)

def row (t : Nat) := frame r.x t

def state : Nat → Job
  | 0 => startJob r.scale r.data r.table r.input
  | t+1 => (state t).advance r.scale r.data r.table (r.row t)

def scan (t : Nat) := (r.state t).peek r.data (r.row t)

def issue (t : Nat) :=
  match r.scan t with
  | none => 0
  | some (j,_) => (emit r.table j (r.row t 11)).length

def message (t : Nat) :=
  if t<delay r.data then 0 else r.issue (t-delay r.data)

theorem after {t j n : Nat} (e : r.scan t=some (j,n)) :
    r.state (t+1)=prepare r.scale r.table j n (r.row t 11) := by
  rw [state]
  rw [scan,Job.peek] at e
  split at e
  · rename_i h
    simp only [Bool.and_eq_true,beq_iff_eq,Option.isNone_iff_eq_none] at h
    simp only [Option.some.injEq,Prod.mk.injEq] at e
    rw [Job.advance,if_pos h.1.1,h.1.2,h.2]
    simp only [e.1,e.2]
  contradiction

structure Segment (t u j n : Nat) : Prop where
  atEnd : r.scan u=some (j,n)
  quiet : ∀ k, t≤k → k<u → r.scan k=none

theorem keep {c : Job} {t u : Nat} (h : r.state t=c) (le : t≤u)
    (miss : ∀ k, t≤k → k<u → c.test.check r.data (r.row k)≠true) :
    r.state u=c ∧ ∀ k, t≤k → k<u → r.scan k=none := by
  induction u with
  | zero => exact ⟨by rwa [show t=0 by omega] at h,by intro k _ _;omega⟩
  | succ u ih =>
    by_cases e : t=u+1
    · exact ⟨e ▸ h,by intro k _ _;omega⟩
    obtain ⟨a,b⟩ := ih (by omega) (fun k l v => miss _ l (by omega))
    have m := miss u (by omega) (by omega)
    constructor
    · rw [state,a,Job.advance,if_neg m]
    intro k l v
    by_cases f : k=u
    · rw [f,scan,a,Job.peek]
      simp [m]
    exact b k l (by omega)

end Reader
end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan
