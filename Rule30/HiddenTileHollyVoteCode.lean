import Rule30.HiddenTileHollyVoteTap

/-! Each turn uses three recent states, advanced to the same date
by the known transitions. Two accurate histories suffice, even
for a noninvertible program. -/
namespace Rule30.HiddenTile.Holly.Home.Toggle.Vote

abbrev Tape := Nat → Bool → Bool

def trace (f : Tape) (a : Bool) : Nat → Bool
  | 0 => a
  | n+1 => f n (trace f a n)

def majority (a b c : Bool) := (a && b) || (a && c) || (b && c)

def compiler (f : Tape) : Program := fun n i =>
  majority
    (f (n+2) (f (n+1) (f n (Hub.first i))))
    (f (n+2) (f (n+1) (Hub.second i)))
    (f (n+2) (Hub.third i))

/-- A flip in a recorded slot. The first three refer to the initial
encoded value. Entry n+3 is a mutation of the actual n-th admission. -/
def Sparse (e : Nat → Bool) := ∀ n,
  (e n=false ∧ e (n+1)=false) ∨ (e n=false ∧ e (n+2)=false) ∨
  (e (n+1)=false ∧ e (n+2)=false)

def record (f : Tape) (a : Bool) (e : Nat → Bool) (n : Nat) :=
  trace f a n ^^ e n

def slots (f : Tape) (a : Bool) (e : Nat → Bool) (n : Nat) :=
  Queue.input [record f a e n,record f a e (n+1),record f a e (n+2)]

variable {e : Nat → Bool}

theorem digits (x y z : Bool) :
    let i := Queue.input [x,y,z]
    Hub.first i=x ∧ Hub.second i=y ∧ Hub.third i=z := by decide +revert +kernel

theorem shift (x y z v : Bool) :
    Hub.shift (Queue.input [x,y,z]) v=Queue.input [y,z,v] := by decide +revert +kernel

theorem two (x y z d : Bool) :
    ((x=d ∧ y=d) ∨ (x=d ∧ z=d) ∨ (y=d ∧ z=d)) → majority x y z=d := by
  decide +revert +kernel

theorem correct (h : Sparse e) (f : Tape) (a : Bool) (n : Nat) :
    compiler f n (slots f a e n)=trace f a (n+3) := by
  rw [compiler,slots,(digits _ _ _).1,(digits _ _ _).2.1,(digits _ _ _).2.2]
  apply two
  rcases h n with ⟨b,c⟩ | ⟨b,c⟩ | ⟨b,c⟩
  · left; simp only [record,b,c,Bool.xor_false,trace,true_and]
  · right; left; simp only [record,b,c,Bool.xor_false,trace,true_and]
  · right; right; simp only [record,b,c,Bool.xor_false,trace,true_and]

theorem repeats {f : Tape} {k p : Nat} (a : 0<p) (h : ∀n,k≤n → f (n+p)=f n) :
    Repeats (compiler f) k p := by
  refine ⟨a,fun j l => ?_⟩
  funext i
  rw [compiler,compiler,show j+p+2=j+2+p by omega,show j+p+1=j+1+p by omega,
    h _ (by omega),h _ (by omega),h j l]

end Rule30.HiddenTile.Holly.Home.Toggle.Vote
