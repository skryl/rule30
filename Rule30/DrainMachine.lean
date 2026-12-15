import Rule30.DrainSymbols

/-!
A compute sweep simulates one complete pass through the old source
word. The check sweep retains alternate marks. The timer sweep does
the same to active clock letters. Both branch on the total parity.
-/
namespace Rule30.Drain
open Plan (Target)
open Token

def digit (w : Word) := w.map Token.bit

def count (j : Job) : Token → Nat :=
  match j with
  | .compute => Token.data
  | .check => Token.alarm
  | .timer => Token.active

def reduce (r : Nat) : Token → Tape
  | .warn => if r%2=1 then [.warn] else []
  | a => [a]

def half (r : Nat) : Token → Tape
  | .clock true => [.clock (decide (r%2=1))]
  | a => [a]

variable (p : Target)

def move (q : p.Phase) (r : Nat) := slot p (q.val+r)

def write (q : p.Phase) : Token → Tape
  | .clock _ => List.replicate (capacity p.width) (.clock true)
  | .warn => []
  | .bit b => (if q=p.mark ∧ b=true then [.warn] else []) ++ digit (p.emit q b)

def emit (c : Control p) (r : Nat) : Token → Tape :=
  match c.1 with
  | .compute => write p (move p c.2 r)
  | .check => reduce r
  | .timer => half r

def switch (c : Control p) (r : Nat) : Option (Control p) :=
  match c.1 with
  | .compute => some (.check,move p c.2 r)
  | .check => if r%2=1 then none else some (.timer,c.2)
  | .timer => if r%2=1 then some (.compute,c.2) else some (.check,c.2)

def machine : Machine (Control p) Token where
  states := controls p
  alphabet := letters
  modulus := 2*p.prog.size
  positive := Nat.mul_pos (by decide) p.prog.positive
  weight c := count c.1
  emit := emit p
  switch := switch p

theorem parity (r : Nat) : r%(machine p).modulus%2=r%2 :=
  Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right _ _)

theorem phase (q : p.Phase) (r : Nat) :
    move p q (r%(machine p).modulus)=move p q r := by
  apply Fin.ext
  change (q.val+r%(2*p.prog.size))%p.prog.size=(q.val+r)%p.prog.size
  rw [←Nat.add_mod_mod,Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left _ _),Nat.add_mod_mod]

theorem next_bit (q : p.Phase) (r : Nat) :
    move p q (r+1)=p.inc (move p q r) := by
  apply Fin.ext
  simp [move,slot,Target.inc,Nat.mod_add_mod,Nat.add_assoc]

theorem read_count (c : Control p) (v : Tape) :
    (machine p).mass c v=sum (count c.1) v := by
  induction v with
  | nil => rfl
  | cons a v ih => rw [Machine.mass,sum,ih];rfl

theorem branch (c : Control p) (v : Tape) :
    (machine p).choose c v=switch p c (sum (count c.1) v) := by
  rw [Machine.choose,read_count]
  change switch p c _=_
  rcases c with ⟨j,q⟩
  cases j <;> simp only [switch,phase,parity]

theorem output (c : Control p) (r : Nat) (a : Token) (v : Tape) :
    (machine p).out c r (a::v)=emit p c r a ++
      (machine p).out c (r+count c.1 a) v := by
  rw [Machine.out]
  change emit p c _ a ++ (machine p).out c (r+count c.1 a) v=_
  congr 1
  rcases c with ⟨j,q⟩
  cases j with
  | compute => simp only [emit,phase]
  | check => cases a <;> simp only [emit,reduce,parity]
  | timer =>
    cases a with
    | clock b => cases b <;> simp only [emit,half,parity]
    | _ => rfl

end Rule30.Drain
