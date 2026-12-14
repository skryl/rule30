import Rule30.MotorLoop

/-!
One 22-tick return writes a function of two literal bits. On the next
return attempt, that very cell determines whether the frame is restored.
All formulas allow an arbitrary suffix. Diagnostic changes are parameterized
separately so that no edit occurs in the natural orbit.
-/
namespace Rule30.Quick.Seven.Library.Steer.Motor.Loop

def args (a b : Bool) (u : Nat) := 0x715a24+a.toNat+2*b.toNat+2^36*u
def nand (a b : Bool) := !(a && b)
def insert (a b : Bool) := a && nand a b

def change (e : Bool) (n w : Nat) := if e then w ^^^ (2^n) else w

/-- The word behind the head at tick eleven. The switch names an optional
single-cell experiment on the right copy of NAND, at site 109. -/
def interim (a b : Bool) (u : Nat) (e : Bool) :=
  change e 59 (middle (args a b u))

def finalWord (a b : Bool) (u : Nat) (e : Bool) :=
  advance (interim a b u e)

def written (a b : Bool) (u : Nat) (e : Bool) :=
  finalWord a b u e / 2^62

theorem mod_change {w v n : Nat} (h : w%2^n=v%2^n) (e : Bool) (i : Nat) :
    change e i w%2^n=change e i v%2^n := by
  cases e
  · exact h
  simp only [change,↓reduceIte,Nat.xor_mod_two_pow,h]

theorem raw (a b : Bool) (u : Nat) :
    (args a b u).testBit 0=a ∧ (args a b u).testBit 1=b := by
  have h : args a b u%2^2=args a b 0%2^2 := by unfold args;omega
  rw [mod_bits h (show 0<2 by decide),mod_bits h (show 1<2 by decide)]
  cases a <;> cases b <;> decide

theorem midway (a b : Bool) (u : Nat) :
    middle (args a b u)%2^86=middle (args a b 0)%2^86 := by
  apply advance_congr
  unfold load args
  omega

theorem logic (a b : Bool) (u : Nat) :
    symbol (middle (args a b u))=(if nand a b then 53 else 5) := by
  have h := midway a b u
  have c : symbol (middle (args a b u))=symbol (middle (args a b 0)) := by
    unfold symbol
    omega
  rw [c]
  cases a <;> cases b <;> decide +kernel

theorem enabled_args (a b : Bool) (u : Nat) : enabled (args a b u)=true := by
  rw [enabled,logic]
  cases nand a b <;> rfl

theorem logic_cells (a b : Bool) (u : Nat) :
    let x := start 19 (args a b u)
    x 111=a ∧ x 112=b ∧ run x 11 108=nand a b ∧ run x 11 109=nand a b := by
  let v := args a b u
  have l : run (start 19 v) 11 108=(symbol (middle v)).testBit 4 :=
    code_cell 19 v (i:=4) (by decide)
  have r : run (start 19 v) 11 109=(symbol (middle v)).testBit 5 :=
    code_cell 19 v (i:=5) (by decide)
  refine ⟨(literal 19 v 0).trans (raw a b u).1,(literal 19 v 1).trans (raw a b u).2,?_⟩
  dsimp only [v] at l r
  rw [l,r,logic]
  cases nand a b <;> decide

theorem final_low (a b : Bool) (u : Nat) (e : Bool) :
    finalWord a b u e%2^74=finalWord a b 0 e%2^74 := by
  exact advance_congr (mod_change (midway a b u) e 59)

theorem written_low (a b : Bool) (u : Nat) (e : Bool) :
    written a b u e%2^12=written a b 0 e%2^12 := by
  unfold written
  rw [←Nat.mod_mul_right_div_self,←Nat.mod_mul_right_div_self]
  exact congrArg (· /2^62) (final_low a b u e)

/-- In every input case, the write is A AND the physically computed
NAND value, also when just that NAND cell is toggled. -/
theorem value (a b : Bool) (u : Nat) (e : Bool) :
    (written a b u e).testBit 0=(a && (nand a b ^^ e)) := by
  rw [mod_bits (written_low a b u e) (show 0<12 by decide)]
  cases a <;> cases b <;> cases e <;> decide +kernel

theorem enabled_low {x y : Nat} (h : x%2^12=y%2^12) : enabled x=enabled y := by
  have e : middle x%2^62=middle y%2^62 := by
    apply advance_congr
    unfold load
    omega
  have z : symbol (middle x)=symbol (middle y) := by unfold symbol;omega
  rw [enabled,enabled,z]

theorem branch (a b : Bool) (u : Nat) (changeBit : Bool) :
    enabled (change changeBit 0 (written a b u false))=(!(insert a b ^^ changeBit)) := by
  rw [enabled_low (mod_change (written_low a b u false) changeBit 0)]
  cases a <;> cases b <;> cases changeBit <;> decide +kernel

theorem special (u : Nat) :
    finalWord true false u true=load (written true false u true) := by
  have h := final_low true false u true
  have t : finalWord true false 0 true%2^62=frame 224 := by decide +kernel
  rw [written,load]
  omega

theorem edited_branch (u : Nat) (changeBit : Bool) :
    enabled (change changeBit 0 (written true false u true))=(!changeBit) := by
  rw [enabled_low (mod_change (written_low true false u true) changeBit 0)]
  cases changeBit <;> decide +kernel

end Rule30.Quick.Seven.Library.Steer.Motor.Loop
