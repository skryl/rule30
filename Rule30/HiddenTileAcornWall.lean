import Rule30.HiddenTileAcornTable

/-! The western half is installed only at tick zero. The low
cell of the register keeps each successive column intact. -/
namespace Rule30.HiddenTile.Acorn

def turn (z : Nat) := ((z>>>1) &&& 2097151) ||| ((z &&& 1)<<<21)
def predecessor (z : Nat × Nat) := (turn z.1 ^^^ (z.1 ||| z.2),z.1)

def column : Nat → Nat × Nat
  | 0 => (0x27ffee,0x100000)
  | n+1 => predecessor (column n)

def west (p n : Nat) := (column n).1.testBit p
def West (x : Row) (p : Nat) := ∀ n : Nat, x (-1-↑n)=west p n

theorem turned (z p : Nat) (l : p<22) :
    (turn z).testBit p=z.testBit ((p+1)%22) := by
  rw [turn,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftRight,
    show 2097151=2^21-1 by decide,Nat.testBit_two_pow_sub_one,
    Nat.testBit_shiftLeft,Nat.testBit_and]
  by_cases h : p<21
  · simp [h,show ¬21≤p by omega,show 1+p=(p+1)%22 by omega]
  rw [show p=21 by omega]
  simp

theorem back (n p : Nat) (l : p<22) :
    west p (n+1)=(west ((p+1)%22) n ^^ (west p n || (column n).2.testBit p)) := by
  simp only [west,column,predecessor,Nat.testBit_xor,Nat.testBit_or,turned _ _ l]

variable {x : Row} {p : Nat}

theorem West.pin (h : West x p) : x (-1)=clock p := h 0

theorem West.next (h : West x p) (l : p<22)
    (z : (clock p || x 0)=(clock p || shield p)) : West (step x) ((p+1)%22) := by
  intro n
  have c : (x (-1-↑n) || x (-1-↑n+1))=(west p n || (column n).2.testBit p) := by
    cases n with
    | zero =>
      rw [show (-1: Int)-↑(0:Nat)= -1 by decide,h.pin,show (-1:Int)+1=0 by decide]
      exact z
    | succ n =>
      rw [show (-1:Int)-↑(n+1)+1= -1-↑n by omega,h n,h (n+1)]
      rfl
  rw [step,localRule,c,show (-1:Int)-↑n-1= -1-↑(n+1) by omega,h _,back _ _ l]
  simp

end Rule30.HiddenTile.Acorn
