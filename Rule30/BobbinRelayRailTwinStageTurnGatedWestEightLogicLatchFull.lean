import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLogicLatchThirdRun

/-!
The same three positive literal sites give a full adder. The sum
and carry appear at different dates at the one physical register.
The fixed controller continues operating after each read.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic.Trio.Latch.Third
set_option Elab.async false
set_option maxRecDepth 96000
set_option maxHeartbeats 99000000

def parity (d e f : Bool) := d ^^ e ^^ f
def majority (d e f : Bool) := (d && e) || (d && f) || (e && f)

/-- Force each complete operation before descending to the next.
This keeps the kernel stack bounded by a short run and the countdown. -/
def advance (w : Nat) : Nat → Nat
  | 0 => w
  | q+1 => match run w with
    | 0 => advance 0 q
    | a+1 => advance (a+1) q

theorem spin (w q : Nat) : register w (q+1)=register (run w) q := by
  induction q with
  | zero => rfl
  | succ q ih => exact congrArg run ih

theorem fast (w q : Nat) : register w q=advance w q := by
  induction q generalizing w with
  | zero => rfl
  | succ q ih =>
    rw [spin,advance,ih]
    cases run w <;> rfl

variable (d e f : Bool)

theorem truth :
    let w := launch d e f
    pin w (16*187) 3=(d && e && f) ∧
    pin w (16*212) 3=parity d e f ∧
    pin w (16*244) 3=majority d e f := by
  simp only [field,boundary,fast]
  cases d <;> cases e <;> cases f <;> decide +kernel

theorem add : (parity d e f).toNat + 2*(majority d e f).toNat=
    d.toNat+e.toNat+f.toNat := by
  cases d <;> cases e <;> cases f <;> decide

theorem fullAdder :
    let x := row (launch d e f)
    (Rule30.run x 27136 (-3389)).toNat+2*(Rule30.run x 31232 (-3901)).toNat=
      d.toNat+e.toNat+f.toNat := by
  change (pin (launch d e f) (16*212) 3).toNat + 2*(pin (launch d e f) (16*244) 3).toNat=_
  rw [(truth d e f).2.1,(truth d e f).2.2]
  exact add d e f

theorem feed :
    let w := launch d e f
    pin w (16*211+8) 5=parity d e f ∧ pin w (16*212+6) 0=parity d e f ∧
    pin w (16*243+8) 5=majority d e f ∧ pin w (16*244+6) 0=majority d e f := by
  have a := active d e f
  obtain ⟨_,s,c⟩ := truth d e f
  exact ⟨(autonomous a 211).2.2.symm.trans s,(autonomous a 212).1.trans s,
    (autonomous a 243).2.2.symm.trans c,(autonomous a 244).1.trans c⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic.Trio.Latch.Third
