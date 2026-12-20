import Rule30.TrackSpoolLine

/-! Compress a whole Track turn for any payload (01)^d.
A zero token means one literal 0. A positive token n means n copies
of 01 in paired mode and n copies of 1 in plain mode. One token
can turn into arbitrarily many zeros but at most one positive token. -/
namespace Rule30.TrackSpool.Settle
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
set_option Elab.async false

abbrev Tokens := List Nat
abbrev driver (d : Nat) := Track.machine (letters d)

def live (r : Bool) (n : Nat) : Word := if r then letters n else List.replicate n true
def piece (r : Bool) : Nat → Word
  | 0 => [false]
  | n+1 => live r (n+1)
def decode (r : Bool) (v : Tokens) : Word := v.flatMap (piece r)
def pack : Nat → Tokens
  | 0 => []
  | n+1 => [n+1]
def copies (d : Nat) (p : Bool) (n : Nat) := if p then d*n else n
def parity (q : Bool) (n : Nat) := if n%2=0 then q else !q
def kept (q : Bool) (n : Nat) := if q then n/2 else (n+1)/2

def single (d : Nat) (r p q : Bool) : Nat → Bool × Tokens
  | 0 => (!q,if q then [] else [0])
  | n+1 =>
    if r then
      (q,if q then pack (copies d p (n+1)) else List.replicate (n+1) 0)
    else (parity q (n+1),pack (copies d p (kept q (n+1))))

def scan (d : Nat) (r p q : Bool) : Tokens → Bool × Tokens
  | [] => (q,[])
  | n::v =>
    let a := single d r p q n
    let b := scan d r p a.1 v
    (b.1,a.2++b.2)

theorem load (w : Word) : decode false (w.map Bool.toNat)=w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [List.map_cons,decode,List.flatMap_cons,←decode,ih]
    cases b <;> rfl

theorem unpack (r : Bool) (n : Nat) : decode r (pack n)=live r n := by
  cases n with
  | zero => cases r <;> rfl
  | succ n => rw [pack,decode,List.flatMap_cons,List.flatMap_nil,List.append_nil];rfl

theorem blank (r : Bool) (n : Nat) :
    decode r (List.replicate n 0)=List.replicate n false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,decode,List.flatMap_cons,←decode,ih];rfl

theorem more (d : Nat) (p : Bool) (n : Nat) :
    (if p then letters d else [true]) ++ live p (copies d p n)=
      live p (copies d p (n+1)) := by
  cases p
  · rfl
  simp only [live,copies,↓reduceIte,Line.extend,Nat.mul_succ,Nat.add_comm d]

theorem aligned (d : Nat) (p : Bool) (n : Nat) :
    (driver d).walk p true (letters n)=(true,live p (copies d p n)) := by
  induction n with
  | zero => cases p <;> simp only [copies,live,Nat.mul_zero,↓reduceIte,Bool.false_eq_true] <;> rfl
  | succ n ih =>
    rw [show letters (n+1)=pair++letters n from rfl,Weave.Machine.append,
      show (driver d).walk p true pair=(true,if p then letters d else [true]) by
        cases p <;> simp [pair,Weave.Machine.walk,driver,Track.machine,Track.emit]]
    dsimp only
    rw [ih,more]

theorem crossed (d : Nat) (p : Bool) (n : Nat) :
    (driver d).walk p false (letters n)=(false,List.replicate n false) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show letters (n+1)=pair++letters n from rfl,Weave.Machine.append,
      show (driver d).walk p false pair=(false,[false]) by cases p <;> rfl]
    dsimp only
    rw [ih];rfl

theorem plain (d : Nat) (p q : Bool) (n : Nat) :
    (driver d).walk p q (List.replicate n true)=
      (parity q n,live p (copies d p (kept q n))) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 | 1 =>
      cases p <;> cases q <;>
        simp [parity,kept,copies,live,List.replicate_succ,Weave.Machine.walk,driver,
          Track.machine,Track.emit,show letters 0=[] from rfl]
    | n+2 =>
      rw [show List.replicate (n+2) true=[true,true]++List.replicate n true by rfl,
        Weave.Machine.append,
        show (driver d).walk p q [true,true]=(q,if p then letters d else [true]) by
          cases p <;> cases q <;> simp [Weave.Machine.walk,driver,Track.machine,Track.emit]]
      dsimp only
      rw [ih n (by omega),more,show parity q (n+2)=parity q n by
        unfold parity;rw [show (n+2)%2=n%2 by omega],
        show kept q (n+2)=kept q n+1 by unfold kept;split <;> omega]

theorem localStep (d : Nat) (r p q : Bool) (n : Nat) :
    (driver d).walk p q (piece r n)=
      ((single d r p q n).1,decode p (single d r p q n).2) := by
  cases n with
  | zero => cases p <;> cases q <;> rfl
  | succ n =>
    cases r
    · simp only [single,Bool.false_eq_true,↓reduceIte,unpack];exact plain _ _ _ _
    cases q
    · simp only [single,Bool.false_eq_true,↓reduceIte,blank];exact crossed _ _ _
    simp only [single,↓reduceIte,unpack];exact aligned _ _ _

theorem commute (d : Nat) (r p q : Bool) (v : Tokens) :
    (driver d).walk p q (decode r v)=
      ((scan d r p q v).1,decode p (scan d r p q v).2) := by
  induction v generalizing q with
  | nil => rfl
  | cons a v ih =>
    rw [decode,List.flatMap_cons,←decode,Weave.Machine.append,localStep,scan]
    dsimp only
    rw [ih]
    simp only [decode,List.flatMap_append]

end Rule30.TrackSpool.Settle
