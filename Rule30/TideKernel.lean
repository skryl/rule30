/-! Four packed Rule 30 calculations for the moving singleton experiment.
These definitions have no dependence on the receiver or on a compiler.
The least significant bit always denotes the stationary source site 6.
The left neighbor carries the 11-tick word 01111111101. -/
namespace Rule30.TideKernel

def cycleBit (x b : Nat) :=
  Nat.xor (Nat.lor (Nat.shiftLeft x 1) b) (Nat.lor x (Nat.shiftRight x 1))

def lastTen (v : Nat) : Nat :=
  cycleBit (cycleBit (cycleBit (cycleBit (cycleBit (cycleBit (cycleBit (cycleBit (cycleBit (cycleBit (v) 1) 1) 1) 1) 1) 1) 1) 1) 0) 1

def cycle (v : Nat) := lastTen (cycleBit v 0)
def two (v : Nat) := cycleBit (cycleBit v 0) 1

def blocks (v : Nat) : Nat → Nat
  | 0 => v
  | n+1 => cycle (blocks v n)

def mask (flip : Bool) : Nat := if flip then 1 <<< 97122 else 0

/-- Starting at tick 97,119, step to the generated contact. Then
optionally toggle it and finish the current eleven-tick cycle. -/
def restart (v : Nat) (flip : Bool) :=
  lastTen ((cycleBit v 0) ^^^ mask flip)

def score (v : Nat) := (two v).testBit 0

def result (z : Nat) (flip : Bool) :=
  score (blocks (restart (blocks z 8829) flip) 36669)

theorem join (z v w i n j : Nat) (h : blocks z i=v) (e : blocks v n=w) (l : i+n=j) :
    blocks z j=w := by
  have c : blocks z (i+n)=blocks (blocks z i) n := by
    clear e l
    induction n with
    | zero => rfl
    | succ n ih => rw [←Nat.add_assoc,blocks,blocks,ih]
  rw [←l,c,h,e]

theorem finish (z p q v : Nat) (flip b : Bool)
    (h : blocks z 8829=p) (r : restart p flip=q) (j : blocks q 36669=v)
    (e : score v=b) : result z flip=b := by
  rw [result,h,r,j,e]

end Rule30.TideKernel
