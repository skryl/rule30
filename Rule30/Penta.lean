import Rule30.PentaModel

/-! A five-rule tag table in the one-position representation.
Only residue four depends on the program P. -/
namespace Rule30.Penta

abbrev Digit := Fin 5
abbrev Tape := List Digit
abbrev State := ForwardLoom.Bobbin.Fifo.State

def next (p r : Digit) : Digit :=
  if r=1 then p+2 else if r=3 then p+1 else p

def put (P : Tape) (p r : Digit) : Tape :=
  if r=3 then [] else if r=4 then P.map (p+·) else [p]

def pre (u : Tape) (s : State) : State := ⟨s.write,u++s.ones⟩

def send (P : Tape) (p : Digit) : Tape → State
  | [] => ⟨p,[]⟩
  | r::w => pre (put P p r) (send P (next p r) w)

def turn (P : Tape) (s : State) := send P s.write s.ones

def turns (P : Tape) (s : State) : Nat → State
  | 0 => s
  | n+1 => turn P (turns P s n)

def drains (P : Tape) (s : State) := ∃n,(turns P s n).ones=[]

theorem send.append (P : Tape) (p : Digit) (u v : Tape) :
    send P p (u++v)=pre (send P p u).ones (send P (send P p u).write v) := by
  induction u generalizing p with
  | nil => rfl
  | cons r u ih =>
    rw [List.cons_append,send,send,ih]
    simp only [pre,List.append_assoc]

theorem turns.add (P : Tape) (s : State) (n m : Nat) :
    turns P s (n+m)=turns P (turns P s n) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Nat.add_succ,turns,ih];rfl

theorem zeroProgram (P : Tape) : put P 0 4=P := by
  have e : (fun z : Digit => 0+z)=id := by
    funext r
    exact (by decide : ∀r : Digit,0+r=r) r
  change P.map (fun z : Digit => 0+z)=P
  rw [e,List.map_id]

end Rule30.Penta
