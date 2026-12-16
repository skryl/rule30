import Rule30.DoubleRelayBobbinWeaveOdd

/-! An eight-phase program with a variable-length binary tape.
The incoming global instruction p chooses expansion by three or
five. The next tape stores all running parities of the old tape.
The parity of the whole old tape decides whether p changes. -/
namespace Rule30.DoubleRelay.Bobbin.Weave.Prefix
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def cell (p a : Bool) : Word :=
  if p then [a,false,false,false,false] else [a,false,false]
def stretch (p : Bool) (w : Word) := w.flatMap (cell p)
def prefixes (q : Bool) : Word → Word
  | [] => []
  | b::w => (q ^^ b)::prefixes (q ^^ b) w
def parity (q : Bool) : Word → Bool
  | [] => q
  | b::w => parity (q ^^ b) w

def machine : Machine where
  delta _ a := a
  out p q a := cell p (p ^^ (q ^^ a))
def code := machine.compile
def states (p : Bool) (w : Word) := machine.state (p,w)
def control (p : Bool) (w : Word) (k : Nat) := (states p w k).1
def tape (p : Bool) (w : Word) (k : Nat) := (states p w k).2

theorem parity_start (q : Bool) (w : Word) : parity q w=(q ^^ parity false w) := by
  have e (r : Bool) (v : Word) : parity (q ^^ r) v=(q ^^ parity r v) := by
    induction v generalizing r with
    | nil => rfl
    | cons b v ih => rw [parity,parity,Bool.xor_assoc,ih]
  simpa using e false w

theorem walked (p q : Bool) (u : Word) :
    machine.walk p q u=(parity q u,stretch p (prefixes (p ^^ q) u)) := by
  induction u generalizing q with
  | nil => rfl
  | cons b u ih =>
    simp only [Machine.walk,ih,parity,prefixes,stretch,List.flatMap_cons,Bool.xor_assoc]
    rfl

theorem action (p : Bool) (u : Word) :
    machine.turn (p,u)=(p ^^ parity false u,stretch p (prefixes false u)) := by
  rw [Machine.turn,walked,parity_start]
  simp

theorem prefixes_length (q : Bool) (u : Word) : (prefixes q u).length=u.length := by
  induction u generalizing q with
  | nil => rfl
  | cons b u ih => rw [prefixes,List.length_cons,List.length_cons,ih]

theorem stretch_length (p : Bool) (u : Word) : (stretch p u).length=scale p*u.length := by
  induction u with
  | nil => simp [stretch]
  | cons b u ih =>
    rw [stretch,List.flatMap_cons,List.length_append,←stretch,ih,List.length_cons,
      show (cell p b).length=scale p by cases p <;> rfl,Nat.mul_succ,Nat.add_comm]

theorem next (p : Bool) (u : Word) (k : Nat) :
    states p u (k+1)=machine.turn (control p u k,tape p u k) := rfl

theorem rate (p : Bool) (u : Word) (k : Nat) :
    (tape p u (k+1)).length=scale (control p u k)*(tape p u k).length := by
  rw [tape,next,action,stretch_length,prefixes_length]

theorem growth (p : Bool) (u : Word) (k : Nat) : 3^k*u.length≤(tape p u k).length := by
  induction k with
  | zero => rw [Nat.pow_zero,Nat.one_mul];exact Nat.le_refl _
  | succ k ih =>
    rw [rate,Nat.pow_succ,Nat.mul_comm (3^k),Nat.mul_assoc]
    exact Nat.mul_le_mul (by unfold scale;split <;> decide) ih

theorem live (p : Bool) (u : Word) (h : u≠[]) : ¬Stops code (p,u) := by
  rw [code,Machine.terminal]
  rintro ⟨k,e⟩
  have l := growth p u k
  change tape p u k=[] at e
  rw [e,List.length_nil] at l
  exact Nat.not_le.mpr (Nat.mul_pos (Nat.pow_pos (by decide)) (List.length_pos_iff.mpr h)) l

theorem reached (p : Bool) (u : Word) (k : Nat) :
    iterateSource CTS.next (start code (p,u)) (clock code (p,u) k)=
      start code (control p u k,tape p u k) := machine.reached _ _

end Rule30.DoubleRelay.Bobbin.Weave.Prefix
