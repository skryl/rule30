import Rule30.TwoMachine

/-!
The controller chooses which register to increment and which test
to issue first. An increment on the opposite register is spent before
testing that register in turn. Positive first tests switch the choice,
and zero first tests repeat it. Both operands are ordinary naturals.
-/
namespace Rule30.Two.Choice

inductive PC
  | entry (yFirst : Bool)
  | test (yFirst : Bool)
  | spare (yFirst firstZero : Bool)
  | other (yFirst firstZero : Bool)
  | stop
  | sink
  deriving DecidableEq, Repr

def test (y : Bool) (nz z : PC) : Instr PC := if y then .decY nz z else .decX nz z

def program : PC → Instr PC
  | .entry g => if g then .incX (.test g) else .incY (.test g)
  | .test g => test g (.spare g false) (.spare g true)
  | .spare g z => test (!g) (.other g z) .sink
  | .other g z =>
    let r := PC.entry (if z then g else !g)
    test (!g) r (if z then (if g then .sink else .stop) else r)
  | .stop => .halt
  | .sink => .decX .sink .sink

def firstEmpty (x y : Nat) (g : Bool) := decide ((if g then y else x)=0)
def select (x y : Nat) (g : Bool) := if g then decide (y=0) else decide (x≠0)

def entry (x y : Nat) (g : Bool) : Config PC := ⟨.entry g,x,y⟩
def head (x y : Nat) (g : Bool) : Config PC := ⟨.test g,x+g.toNat,y+(!g).toNat⟩
def spare (x y : Nat) (g : Bool) : Config PC :=
  ⟨.spare g (firstEmpty x y g),if g then x+1 else x-1,if g then y-1 else y+1⟩
def other (x y : Nat) (g : Bool) : Config PC :=
  ⟨.other g (firstEmpty x y g),if g then x else x-1,if g then y-1 else y⟩

theorem issue (x y : Nat) (g : Bool) : step program (entry x y g)=head x y g := by
  cases g <;> rfl

theorem tested (x y : Nat) (g : Bool) : step program (head x y g)=spare x y g := by
  cases g <;> cases x <;> cases y <;> rfl

theorem spent (x y : Nat) (g : Bool) : step program (spare x y g)=other x y g := by
  cases g <;> rfl

theorem advance (x y : Nat) (g : Bool) (h : 0<max x y) :
    step program (other x y g)=entry (x-1) (y-1) (select x y g) := by
  cases g <;> cases x <;> cases y <;> first | rfl | omega

theorem nextPC (x y : Nat) (g : Bool) :
    select x y g=if firstEmpty x y g then g else !g := by
  cases g <;> cases x <;> cases y <;> rfl

theorem lap (x y : Nat) (g : Bool) (h : 0<max x y) :
    iterateSource (step program) (entry x y g) 4=entry (x-1) (y-1) (select x y g) := by
  change step program (step program (step program (step program _)))=_
  rw [issue,tested,spent,advance x y g h]

def accepts (x y : Nat) (g : Bool) := x<y ∨ x=y ∧ g=decide (x%2=1)

theorem accepts_next (x y : Nat) (g : Bool) (h : 0<max x y) :
    accepts (x-1) (y-1) (select x y g) ↔ accepts x y g := by
  cases g <;> cases x <;> cases y <;> simp [accepts,select] <;> omega

theorem accepts_flip (x y : Nat) (g : Bool) :
    accepts x y (!g) ↔ (if x=y then ¬accepts x y g else accepts x y g) := by
  by_cases e : x=y
  · subst y;cases g <;> simp [accepts]
  simp [accepts,e]

end Rule30.Two.Choice
