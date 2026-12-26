import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineSwitchStore

/-! Repeated execution on the current values at offsets
minus 34 and minus 35. The output of one cycle is the
literal input of the next cycle on the same orbit. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 3500000


attribute [local irreducible] cell

theorem lowXor (u n : Nat) : walk (u ^^^ 1) n=(walk u n ^^^ 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [walk,walk,ih,hop,hop,Nat.shiftRight_xor_distrib,Nat.shiftRight_xor_distrib,
      show (1:Nat) >>> 1=0 by decide,show (1:Nat) >>> 2=0 by decide,
      Nat.xor_zero,Nat.xor_zero,Nat.xor_assoc,Nat.xor_comm 1,←Nat.xor_assoc]

theorem alternate (p q a b e g : Bool) :
    lower p q a b e g true=(lower p q a b e g false ^^^ 1) := by
  decide +revert +kernel

structure State where
  g : Bool
  z : Bool
  deriving DecidableEq

def act (p q a b e : Bool) (v : State) : State :=
  ⟨v.g ^^ carry p q a b e,v.z ^^ (v.g && cross p q) ^^ bias p q a b e⟩

def seq (p q a b e : Bool) (v : State) : Nat → State
  | 0 => v
  | m+1 => act p q a b e (seq p q a b e v m)

def bits (p q a b e : Bool) (v : State) := lower p q a b e v.g v.z
def place (y : Row) (p q a b e : Bool) (v : State) :=
  install y (-35) (bits p q a b e v)

theorem step (p q a b e : Bool) (v : State) :
    walk (bits p q a b e v) 8192=bits p q a b e (act p q a b e v) := by
  rcases v with ⟨g,z⟩
  cases z with
  | false =>
    simp only [bits,act,Bool.false_xor]
    exact checked p q a b e g
  | true =>
    simp only [bits,act]
    rw [alternate,lowXor,checked]
    cases g && cross p q <;> cases bias p q a b e <;>
      simp only [Bool.true_xor,Bool.false_xor,Bool.not_false,Bool.not_true,
        alternate,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]

theorem apart (p q a b e : Bool) (v : State) :
    (bits p q a b e v).testBit 0=v.z ∧ (bits p q a b e v).testBit 1=v.g ∧
    bits p q a b e v >>> 2=code p q a b e := by
  rcases v with ⟨g,z⟩
  decide +revert +kernel

variable {x : Row} {p q a b e : Bool} {v : State} {m : Nat}

theorem recurring (h : Suffix x 0 (-35) (bits p q a b e v)) (m : Nat) :
    Suffix x (8192*m) (-35) (bits p q a b e (seq p q a b e v m)) := by
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [Nat.mul_succ,seq,←step]
    exact ih.after 8192

theorem readState (h : Suffix x 0 (-35) (bits p q a b e v)) (m : Nat) :
    cell x (8192*m) (-34)=(seq p q a b e v m).g ∧
    cell x (8192*m) (-35)=(seq p q a b e v m).z := by
  have w := apart p q a b e (seq p q a b e v m)
  have r := recurring h m
  exact ⟨(r 1).trans w.2.1,(r 0).trans w.1⟩

theorem trim (h : Suffix x 0 (-35) (bits p q a b e v)) :
    Suffix x 0 (-33) (code p q a b e) := by
  intro i
  rw [←(apart p q a b e v).2.2,Nat.testBit_shiftRight,
    show (-33:Int)+↑i= -35+↑(2+i:Nat) by omega,h]

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector
