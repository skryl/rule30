import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineSwitchRelayRun

/-! For each phase and adjacent bit the last two raw
operands are an invertible encoding of two alternatives.
The command bit is excluded from both encoder and decoder.
The selected alternative is the next raw command bit. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector.Relay
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
open Switch.Register (right Shared Cycle)
attribute [local irreducible] cell Switch.Register.right


structure Table where
  lo : Bool
  hi : Bool
  deriving DecidableEq

def applyBit (v : Table) (s : Bool) := if s then v.hi else v.lo

def decode (w : Nat) (a b d : Bool) : Table :=
  ⟨d ^^ offset w false a ^^ (phase w a && b),
    d ^^ offset w true a ^^ (!phase w a && b)⟩

def encode (w : Nat) (a : Bool) (v : Table) : Bool × Bool :=
  let b := v.lo ^^ v.hi ^^ offset w false a ^^ offset w true a
  ⟨b,v.lo ^^ offset w false a ^^ (phase w a && b)⟩

theorem exactPair (w : Nat) (a : Bool) (v : Table) :
    decode w a (encode w a v).1 (encode w a v).2=v := by
  unfold encode decode
  generalize offset w false a=l
  generalize offset w true a=h
  generalize phase w a=q
  rcases v with ⟨x,y⟩
  cases l <;> cases h <;> cases q <;> cases x <;> cases y <;> rfl

theorem invertible (w : Nat) (a b d : Bool) :
    encode w a (decode w a b d)=(b,d) := by
  unfold encode decode
  generalize offset w false a=l
  generalize offset w true a=h
  generalize phase w a=q
  cases l <;> cases h <;> cases q <;> cases b <;> cases d <;> rfl

theorem choose (p : Port) (w : Nat) :
    result p w=applyBit (decode w p.a p.b p.d) p.s := by
  rw [formula,enabled]
  cases e : p.s <;> simp [applyBit,decode]

def entry (x : Row) (j i : Int) (t n : Nat) :=
  let p := state x j i t n
  decode (wait x j i t n) p.a p.b p.d

theorem handoff {x : Row} {i j : Int} (h : Flow.Beacon x j) (l : i+1<j) (t n : Nat) :
    output x j i t (n+1)=applyBit (entry x j i t n) (output x j i t n) :=
  (execute h l t n).trans (choose ..)

theorem two {x : Row} {i j : Int} (h : Flow.Beacon x j) (l : i+1<j) (t n : Nat) :
    output x j i t (n+2)=applyBit (entry x j i t (n+1))
      (applyBit (entry x j i t n) (output x j i t n)) := by
  rw [handoff h l t (n+1),handoff h l]

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector.Relay
