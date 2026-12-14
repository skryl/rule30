import Rule30.RingClock

/-!
Six raw sites per full adder. The sum replaces the middle operand
itself and the last site holds the complemented outgoing carry.
When the two addends differ, replacing just the middle operand by
an independent value gives either a controlled XOR or a controlled AND.
-/
namespace Rule30.RingScan.Add
open Carry

structure Cell where
  a : Bool
  b : Bool
  v : Bool
  legal : v=b ∨ a≠b

abbrev Program := Nat → Cell

def digit (a b : Bool) : Cell := ⟨a,b,b,.inl rfl⟩
def gate (a v : Bool) : Cell := ⟨a,!a,v,.inr (by cases a <;> decide)⟩

def maj (a b c : Bool) := (a && b) || (a && c) || (b && c)

def Cell.sum (d : Cell) (u : Bool) := d.a ^^ d.v ^^ u
def Cell.pass (d : Cell) (u : Bool) :=
  if d.v=d.b then maj d.a d.b u else (!d.a && !u)

def carry (p : Program) (c : Bool) : Nat → Bool
  | 0 => c
  | k+1 => (p k).pass (carry p c k)

def code (d : Cell) : Nat → Bool
  | 0 | 1 | 3 => !d.a
  | 2 => d.v
  | _ => d.b

def header (u : Bool) := if u then cold else hot
def terminator (i : Nat) := decide (i<9 ∧ i≠2)
def index (k : Nat) := 6*k+1
def mark (k : Nat) := index k+2
def endPos (n : Nat) := index n+9

def seed (p : Program) (n : Nat) (c : Bool) : Tape
  | 0 => !c
  | i+1 => if i<6*n then code (p (i/6)) (i%6) else terminator (i-6*n)

variable {n i k : Nat} {p : Program} {c : Bool}

theorem stored (h : k<n) (l : Nat) (lt : l<6) :
    seed p n c (index k+l)=code (p k) l := by
  rw [show index k+l=6*k+l+1 by unfold index;omega,
    seed,if_pos (by omega),show (6*k+l)/6=k by omega,show (6*k+l)%6=l by omega]

theorem last (p : Program) (n : Nat) (c : Bool) (l : Nat) :
    seed p n c (index n+l)=terminator l := by
  rw [show index n+l=6*n+l+1 by unfold index;omega,
    seed,if_neg (by omega),show 6*n+l-6*n=l by omega]

theorem quiet (p : Program) (n : Nat) (c : Bool) (i : Nat) (hi : endPos n≤i) :
    seed p n c i=false := by
  unfold endPos at hi
  rw [show i=index n+(i-index n) by omega,last,terminator,decide_eq_false (by omega)]

theorem literal (h : k<n) :
    seed p n c (index k)=(!(p k).a) ∧ seed p n c (mark k)=(p k).v ∧
    seed p n c (index k+5)=(p k).b := by
  exact ⟨stored h 0 (by decide),stored h 2 (by decide),stored h 5 (by decide)⟩

def feed (q : Carry) (d : Cell) : Nat → Carry
  | 0 => q
  | k+1 => (feed q d k).next (code d k)

theorem truth (d : Cell) (u : Bool) :
    (feed (header u) d 3).bit=d.sum u ∧ feed (header u) d 6=header (d.pass u) := by
  rcases d with ⟨a,b,v,h⟩
  cases a <;> cases b <;> cases v <;> cases u <;> first | exact ⟨rfl,rfl⟩ | simp at h

theorem reading (h : k<n) (u : Bool) (e : state (seed p n c) (index k)=header u)
    (l : Nat) (le : l≤6) :
    state (seed p n c) (index k+l)=feed (header u) (p k) l := by
  induction l with
  | zero => exact e
  | succ l ih =>
    rw [← Nat.add_assoc,state,ih (by omega),stored h _ (by omega),feed]

theorem entry (p : Program) (n : Nat) (c : Bool) (k : Nat) (le : k≤n) :
    state (seed p n c) (index k)=header (carry p c k) := by
  induction k with
  | zero => cases c <;> rfl
  | succ k ih =>
    rw [show index (k+1)=index k+6 by unfold index;omega,
      reading (show k<n by omega) _ (ih (by omega)) 6 (by decide), (truth _ _).2,carry]

theorem result (h : k<n) :
    scan (seed p n c) (mark k)=(p k).sum (carry p c k) ∧
    scan (seed p n c) (index k+5)=(!carry p c (k+1)) := by
  have a := entry p n c k (by omega)
  rw [scan,mark,reading h _ a 3 (by decide),scan,reading h _ a 6 (by decide),
    (truth _ _).1,(truth _ _).2,carry]
  cases (p k).pass (carry p c k) <;> exact ⟨rfl,rfl⟩

theorem mask (u v : Bool) :
    (gate false v).pass u=(u ^^ !v) ∧ (gate true v).pass u=(u && !v) := by
  cases u <;> cases v <;> decide

theorem arithmetic (u a b : Bool) :
    (digit a b).sum u=(a ^^ b ^^ u) ∧ (digit a b).pass u=maj a b u ∧
    a.toNat+b.toNat+u.toNat=((digit a b).sum u).toNat + 2*(maj a b u).toNat := by
  cases u <;> cases a <;> cases b <;> decide

end Rule30.RingScan.Add
