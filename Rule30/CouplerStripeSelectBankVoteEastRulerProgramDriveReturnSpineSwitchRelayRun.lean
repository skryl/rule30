import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineSwitchRelayCode
import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineSwitchPath

/-! Every finite row with the eastern beacon supports
an infinite sequence of these nonlinear gates. A low
guard starts a two-tick update. The result is literally
the source of the following operation. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector.Relay
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
open Switch.Register (right Shared Cycle)
attribute [local irreducible] cell Switch.Register.right


def port (x : Row) (i : Int) (t : Nat) : Port :=
  ⟨right x t i,right x t (i-1),right x t (i-2),right x t (i-3)⟩

def site (i : Int) (n : Nat) := i-3*↑n

def date (x : Row) (j i : Int) (t : Nat) : Nat → Nat
  | 0 => t
  | n+1 =>
    let u := date x j i t n
    u+Flow.wait x j (site i n) u+2

def state (x : Row) (j i : Int) (t n : Nat) := port x (site i n) (date x j i t n)
def wait (x : Row) (j i : Int) (t n : Nat) :=
  Flow.wait x j (site i n) (date x j i t n)
def output (x : Row) (j i : Int) (t n : Nat) := (state x j i t n).s
def address (x : Row) (j i : Int) (t n : Nat) :=
  enabled (state x j i t n) (wait x j i t n)

variable {x : Row} {j i : Int} {t n w : Nat}

theorem holding (h : right x t (i+1)=true) :
    port x i (t+1)=hold (port x i t) := by
  obtain ⟨a,b⟩ := Flow.high h
  simp only [port,hold,a,b,Switch.Register.advance x t (i-2),
    Switch.Register.advance x t (i-3),show i-3+1=i-2 by omega,
    show i-3+2=i-1 by omega,show i-2+1=i-1 by omega,Int.sub_add_cancel]
  rw [Bool.or_comm (right x t (i-1)) (right x t i),
    Bool.or_comm (right x t (i-2)) (right x t (i-1))]

theorem delayed (h : Flow.Hold x i t w) : port x i (t+w)=advance (port x i t) w := by
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [←Nat.add_assoc,holding (h w (by omega)),advance,ih (fun u e => h u (by omega))]

theorem opened (h : right x t (i+1)=false) :
    right x (t+2) (i-3)=emit (port x i t) := by
  have b := (Flow.low h).1
  rw [show t+2=t+1+1 by omega,Switch.Register.advance,
    show i-3+2=i-1 by omega,show i-3+1=i-2 by omega,b,
    Switch.Register.advance,Switch.Register.advance,show i-3+1=i-2 by omega,
    show i-3+2=i-1 by omega,show i-2+1=i-1 by omega,Int.sub_add_cancel]
  exact (show ∀s a b d : Bool,((d ^^ (b || a)) ^^ ((b ^^ (a || s)) || (a ^^ s)))=
    (d ^^ (s && (a == b))) by decide) _ _ _ _

theorem gate (h : Flow.First x i t w) :
    right x (t+w+2) (i-3)=result (port x i t) w := by
  rw [opened h.openAt,delayed h.waiting];rfl

theorem siteNext (i : Int) (n : Nat) : site i (n+1)=site i n-3 := by unfold site;omega

theorem dateNext (x : Row) (j i : Int) (t n : Nat) :
    date x j i t (n+1)=date x j i t n+wait x j i t n+2 := by rw [date,wait]

theorem unbounded (x : Row) (j i : Int) (t n : Nat) : t+2*n≤date x j i t n := by
  induction n with
  | zero => rw [date];omega
  | succ n ih => rw [dateNext];omega

theorem execute (h : Flow.Beacon x j) (l : i+1<j) (t n : Nat) :
    output x j i t (n+1)=result (state x j i t n) (wait x j i t n) := by
  rw [output,state,port,siteNext,dateNext]
  exact gate (Flow.due h (by unfold site;omega) _)

theorem run (h : Flow.Beacon x j) (l : i+1<j) (t n : Nat) :
    let p := state x j i t n
    let w := wait x j i t n
    let u := state x j i t (n+1)
    output x j i t (n+1)=(p.d ^^ offset w p.s p.a ^^ (address x j i t n && p.b)) ∧
    address x j i t (n+1)=
      (output x j i t (n+1) ^^ phase (wait x j i t (n+1)) u.a) := by
  exact ⟨(execute h l t n).trans (formula ..),rfl⟩

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector.Relay
