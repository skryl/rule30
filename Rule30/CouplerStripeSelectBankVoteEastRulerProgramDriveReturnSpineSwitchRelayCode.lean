import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineSwitchCode

/-! A four-cell command independent of the length of the
opening delay. Its polarity depends on the two low bits
of that delay and the adjacent operand. The source alone
then chooses whether to include a second operand. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector.Relay
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000


structure Port where
  s : Bool
  a : Bool
  b : Bool
  d : Bool
  deriving DecidableEq

def hold (p : Port) : Port :=
  ⟨!p.s,!p.a,p.b ^^ (p.s || p.a),p.d ^^ (p.a || p.b)⟩

def advance (p : Port) : Nat → Port
  | 0 => p
  | n+1 => hold (advance p n)

def emit (p : Port) := p.d ^^ (p.s && (p.a == p.b))

def result (p : Port) (w : Nat) := emit (advance p w)

def phase (w : Nat) (a : Bool) :=
  decide (2≤w%4) ^^ (decide (w%2=1) && a)

def enabled (p : Port) (w : Nat) := p.s ^^ phase w p.a

def offset (w : Nat) (s a : Bool) := result ⟨s,a,false,false⟩ w

theorem period (p : Port) (w : Nat) : advance p (w+8)=advance p w := by
  induction w with
  | zero =>
    rcases p with ⟨s,a,b,d⟩
    decide +revert +kernel
  | succ n ih =>
    rw [show n+1+8=n+8+1 by omega,advance,ih,advance]

theorem normalize (p : Port) (w : Nat) : result p w=result p (w%8) := by
  by_cases e : w<8
  · rw [Nat.mod_eq_of_lt e]
  rw [result,show w=w-8+8 by omega,period]
  change result p (w-8)=_
  rw [normalize p (w-8),show (w-8)%8=(w-8+8)%8 by omega]
termination_by w

theorem table (p : Port) (w : Fin 8) :
    result p w.val=(p.d ^^ offset w.val p.s p.a ^^ (enabled p w.val && p.b)) := by
  rcases p with ⟨s,a,b,d⟩
  decide +revert +kernel

theorem formula (p : Port) (w : Nat) :
    result p w=(p.d ^^ offset w p.s p.a ^^ (enabled p w && p.b)) := by
  have e : enabled p w=enabled p (w%8) := by
    unfold enabled phase
    rw [show w%8%4=w%4 by omega,show w%8%2=w%2 by omega]
  rw [normalize,offset,normalize ⟨_,_,_,_⟩ w,e]
  exact table p ⟨w%8,by omega⟩

theorem sensitive (s a b d : Bool) (w : Nat) :
    result ⟨s,a,!b,d⟩ w=(result ⟨s,a,b,d⟩ w ^^ (s ^^ phase w a)) := by
  rw [formula,formula]
  dsimp only [enabled]
  generalize offset w s a=o
  generalize (s ^^ phase w a)=c
  cases o <;> cases c <;> cases b <;> cases d <;> rfl

theorem conditional (s a b d : Bool) (w : Nat) :
    (result ⟨s,a,b,d⟩ w ^^ result ⟨!s,a,b,d⟩ w)=
      (offset w s a ^^ offset w (!s) a ^^ b) := by
  rw [formula,formula]
  dsimp only [enabled]
  generalize offset w s a=o
  generalize offset w (!s) a=u
  generalize phase w a=r
  cases o <;> cases u <;> cases r <;> cases s <;> cases b <;> cases d <;> rfl

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector.Relay
