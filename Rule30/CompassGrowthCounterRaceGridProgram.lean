import Rule30.CompassGrowthCounterRaceGridBits

/-!
Ten ordinary two-counter labels. Each group of three successful
debits earns one credit in X. On exhaustion a zero remainder
returns the entire accumulator to Y, a one halts, and a two
selects an endless increment loop.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Grid
open Rebound (digit nextDigit)

inductive Pc where
  | enter | beginY | debit (r : Fin 3) | credit
  | back | refill | stop | grow
  deriving DecidableEq,Repr

def choose (r : Fin 3) : Pc := if r=0 then .back else if r=1 then .stop else .grow

def program : Pc → Two.Instr Pc
  | .enter | .beginY => .decY (.debit 1) .stop
  | .debit r => .decY (if r=2 then .credit else .debit (nextDigit r)) (choose r)
  | .credit => .incX (.debit 0)
  | .back => .decX .refill .beginY
  | .refill => .incY .back
  | .stop => .halt
  | .grow => .incX .grow

abbrev State := Two.Config Pc
abbrev single := Two.step program
abbrev done := Two.stopped program

def root (x m : Nat) : State := ⟨.enter,x,m⟩
def beginY (m : Nat) : State := ⟨.beginY,0,m⟩
def debit (x m i : Nat) : State := ⟨.debit (digit i),x+i/3,m-i⟩
def credit (x m i : Nat) : State := ⟨.credit,x+i/3,m-i-1⟩
def back (x m i : Nat) : State := ⟨.back,quote x m-i,i⟩
def refill (x m i : Nat) : State := ⟨.refill,quote x m-i-1,i⟩
def stop (x : Nat) : State := ⟨.stop,x,0⟩
def grow (x : Nat) : State := ⟨.grow,x,0⟩

variable {x m i : Nat}

theorem live (c : State) : done c ↔ c.pc=.stop := by
  unfold done Two.stopped
  cases c.pc <;> simp [program]

theorem first (x : Nat) (h : 0<m) : single (root x m)=debit x m 1 := by
  simp [single,Two.step,program,root,debit,Nat.ne_of_gt h];rfl

theorem openY (h : 0<m) : single (beginY m)=debit 0 m 1 := by
  simp [single,Two.step,program,beginY,debit,Nat.ne_of_gt h];rfl

theorem give (x : Nat) (l : i<m) (b : digit i=2) :
    single (debit x m i)=credit x m i := by
  simp [single,Two.step,program,debit,credit,b,Nat.sub_ne_zero_of_lt l]

theorem earned (x m : Nat) (b : digit i=2) :
    single (credit x m i)=debit x m (i+1) := by
  have g : i%3=2 := congrArg Fin.val b
  have e : digit (i+1)=0 := by apply Fin.ext;dsimp [digit];omega
  simp [single,Two.step,program,credit,debit,e,Nat.sub_sub]
  omega

theorem skip (x : Nat) (l : i<m) (b : digit i≠2) :
    single (debit x m i)=debit x m (i+1) := by
  have g : i%3≠2 := fun h => b (Fin.ext h)
  have e : nextDigit (digit i)=digit (i+1) := by apply Fin.ext;dsimp [nextDigit,digit];omega
  simp [single,Two.step,program,debit,b,Nat.sub_ne_zero_of_lt l,Nat.sub_sub,e]
  omega

theorem turn (x : Nat) (h : digit m=0) : single (debit x m m)=back x m 0 := by
  simp [single,Two.step,program,debit,back,quote,h,choose]

theorem yes (x : Nat) (h : digit m=1) : single (debit x m m)=stop (quote x m) := by
  simp [single,Two.step,program,debit,stop,quote,h,choose]

theorem no (x : Nat) (h : digit m=2) : single (debit x m m)=grow (quote x m) := by
  simp [single,Two.step,program,debit,grow,quote,h,choose]

theorem paid (l : i<quote x m) : single (back x m i)=refill x m i := by
  simp [single,Two.step,program,back,refill,Nat.sub_ne_zero_of_lt l]

theorem filled (x m i : Nat) : single (refill x m i)=back x m (i+1) := by
  simp [single,Two.step,program,back,refill,Nat.sub_sub]

theorem again (x m : Nat) : single (back x m (quote x m))=beginY (quote x m) := by
  simp [single,Two.step,program,back,beginY]

theorem loop (x : Nat) : single (grow x)=grow (x+1) := rfl

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Grid
