import Rule30.TagEightCode

namespace Rule30.TagEight

open Letter

/-- True selects the marker C,A. False selects B,D.
An odd final A eats the first marker and exposes the second. -/
def rules : Rules
  | A => [A]
  | B => [C,A]
  | C => [B,D]
  | D => [D,D,D]

def mark (b : Bool) := if b then [C,A] else [B,D]
def pad (n : Nat) (v : Tape) := List.replicate n A ++ v
def input (n : Nat) (b : Bool) := pad n (mark b)

theorem start (p : Rules) (v : Tape) (n : Nat) :
    play p v (n+1)=play p (step p v) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [play,ih,←play]

theorem combine (p : Rules) (v : Tape) (i j : Nat) :
    play p v (i+j)=play p (play p v i) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [←Nat.add_assoc,play,ih,←play]

theorem still (p : Rules) (n : Nat) : play p [] n=[] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [play,ih];rfl

theorem later (p : Rules) (v : Tape) (i : Nat) :
    stops p v ↔ stops p (play p v i) := by
  constructor
  · rintro ⟨k,h⟩
    exact ⟨k,by rw [←combine,Nat.add_comm,combine,h,still]⟩
  rintro ⟨j,h⟩
  exact ⟨i+j,by rw [combine];exact h⟩

theorem shiftA (w : Tape) (m : Nat) : pad (m+1) w=A::pad m w := by
  simp [pad,List.replicate_succ]

theorem pairs (n : Nat) (v : Tape) :
    play rules (pad (2*n) v) n=v++List.replicate n A := by
  induction n generalizing v with
  | zero => simp [play,pad]
  | succ n ih =>
    rw [Nat.mul_succ,shiftA,shiftA,start,proper]
    have e : pad (2*n) v++rules A=pad (2*n) (v++[A]) := by
      simp [pad,List.append_assoc,rules]
    rw [e,ih,List.append_assoc,List.replicate_succ]
    rfl

theorem even (n : Nat) (b : Bool) :
    play rules (input (2*n) b) (n+1)=input n (!b) := by
  rw [play,input,pairs]
  cases b <;> rfl

theorem back (a : Letter) (n : Nat) :
    List.replicate (n+1) a=List.replicate n a++[a] := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun w => a::w) ih

theorem odd (n : Nat) (b : Bool) :
    play rules (input (2*n+1) b) (n+1)=
      (if b then A else D)::List.replicate (n+1) A := by
  have e : input (2*n+1) b=pad (2*n) (A::mark b) := by
    rw [input,pad,pad,back,List.append_assoc]
    rfl
  rw [play,e,pairs,back]
  cases b <;> rfl

end Rule30.TagEight
