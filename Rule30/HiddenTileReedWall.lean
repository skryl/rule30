import Rule30.HiddenTileMastWall

/-! One rearming pulse arrives from the west of a stationary Mast
receiver. The temporal profile specifies only the installation.
Every actual western step is proved from the Rule 30 local rule. -/
namespace Rule30.HiddenTile.Reed

def low := (0x377f:Nat)*((2^4102-1)/(2^14-1))
def full := low ||| ((0x6e03ff77fddff77fddff77fd7f4037f:Nat) <<< 4102) ||| ((0x377f:Nat) <<< 4225)
def init := (full,(0x1f800000000000000000000003fc00:Nat) <<< 4102)
def turn (z : Nat) := ((z>>>1) &&& (2^4238-1)) ||| (((z>>>4225) &&& 1) <<< 4238)
def predecessor (z : Nat × Nat) := (turn z.1 ^^^ (z.1 ||| z.2),z.1)
def column : Nat → Nat × Nat
  | 0 => init
  | n+1 => predecessor (column n)

def index (t : Nat) := if t<4225 then t else 4225+(t-4225)%14
def clock (t : Nat) := init.1.testBit (index t)
def shield (t : Nat) := init.2.testBit (index t)
def west (t n : Nat) := (column n).1.testBit (index t)
def West (x : Row) (t : Nat) := ∀ n : Nat, x (-1-↑n)=west t n

set_option exponentiation.threshold 5000 in
theorem turned (z t : Nat) : (turn z).testBit (index t)=z.testBit (index (t+1)) := by
  rw [turn,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftRight,
    Nat.testBit_two_pow_sub_one,Nat.testBit_shiftLeft,Nat.testBit_and,
    Nat.testBit_shiftRight]
  by_cases g : index t<4238
  · rw [decide_eq_true g,decide_eq_false (by omega : ¬4238≤index t)]
    simp only [Bool.and_true,Bool.false_and,Bool.or_false]
    rw [show 1+index t=index (t+1) by unfold index at *;split at g <;> split <;> split <;> omega]
  have i : index t=4238 := by unfold index at *;split at g <;> split <;> omega
  rw [i,show index (t+1)=4225 by unfold index at *;split at g <;> split <;> omega]
  simp

theorem back (n t : Nat) :
    west t (n+1)=(west (t+1) n ^^ (west t n || (column n).2.testBit (index t))) := by
  simp only [west,column,predecessor,Nat.testBit_xor,Nat.testBit_or,turned]

variable {x : Row} {t : Nat}

theorem West.pin (h : West x t) : x (-1)=clock t := h 0

theorem West.next (h : West x t)
    (z : (clock t || x 0)=(clock t || shield t)) : West (step x) (t+1) := by
  intro n
  have c : (x (-1-↑n) || x (-1-↑n+1))=(west t n || (column n).2.testBit (index t)) := by
    cases n with
    | zero =>
      rw [show (-1: Int)-↑(0:Nat)= -1 by decide,h.pin,show (-1:Int)+1=0 by decide]
      exact z
    | succ n =>
      rw [show (-1:Int)-↑(n+1)+1= -1-↑n by omega,h n,h (n+1)]
      rfl
  rw [step,localRule,c,show (-1:Int)-↑n-1= -1-↑(n+1) by omega,h _,back]
  simp

theorem steady (n : Nat) :
    ∀ p : Fin 14,
      west (4225+p.val) n=Mast.west p.val n ∧
      (column n).2.testBit (index (4225+p.val))=(Mast.column n).2.testBit p.val := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    intro p
    constructor
    · have l := p.isLt
      rw [back,Mast.back _ _ l,(ih p).1,(ih p).2]
      have e := (ih ⟨(p.val+1)%14,by omega⟩).1
      dsimp only [west] at e
      rw [show index (4225+(p.val+1)%14)=index (4225+p.val+1) by
        unfold index;split <;> split <;> omega] at e
      rw [show west (4225+p.val+1) n=Mast.west ((p.val+1)%14) n from e]
    exact (ih p).1

theorem West.restored (a : West x 4225) : Mast.West x 0 := by
  intro n
  exact (a n).trans (steady n 0).1

end Rule30.HiddenTile.Reed
