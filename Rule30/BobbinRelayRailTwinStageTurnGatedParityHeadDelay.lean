import Rule30.BobbinRelayRailTwinStageTurnGatedParityHeadRead

/-!
Both outputs are reused by the next physical switch. Its first activation has delay 0, 3 or 5.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Head
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- The delay to the first 0010 after a packet depends on both inputs. -/
def waitTicks (p c : Bool) := if p then 0 else if c then 3 else 5

def bits (p c a b : Bool) (i : Nat) :=
  if i<span p then (code p c).testBit i else if i=7 then a else b

def stepBits (f : Tape) (i : Nat) :=
  localRule (if i=0 then true else f (i-1)) (f i) (f (i+1))

def prediction (f : Tape) : Nat → Tape
  | 0 => f
  | t+1 => stepBits (prediction f t)

def report (f : Tape) :=
  !(f 0) && !(f 1) && f 2 && !(f 3)

def broken (f : Tape) := f 0 || !(f 1)

def traceOK (f : Tape) : Nat → Bool
  | 0 => report f
  | t+1 => broken f && !(report f) && traceOK (stepBits f) t

theorem calendar (p c a b : Bool) : traceOK (bits p c a b) (waitTicks p c)=true := by
  cases p <;> cases c <;> cases a <;> cases b <;> decide +kernel

theorem predictEq (f : Tape) (t : Nat) :
    prediction f (t+1)=prediction (stepBits f) t := by
  induction t with
  | zero => rfl
  | succ t h => exact congrArg stepBits h

theorem times {f : Tape} {d : Nat} (h : traceOK f d=true) :
    report (prediction f d)=true ∧
    ∀r<d,broken (prediction f r)=true ∧ report (prediction f r)=false := by
  induction d generalizing f with
  | zero => exact ⟨h,fun r u => False.elim (by omega)⟩
  | succ d ih =>
    rw [traceOK,Bool.and_eq_true,Bool.and_eq_true] at h
    obtain ⟨r,v⟩ := ih h.2
    refine ⟨by rw [predictEq];exact r,?_⟩
    intro i l
    cases i with
    | zero => exact ⟨h.1.1,by simpa only [prediction,Bool.not_eq_true'] using h.1.2⟩
    | succ i => rw [predictEq];exact v i (by omega)

variable {y : Row} {z : Int} {p c : Bool}

theorem beyond (h : Edge y z) (t : Nat) : Calm (Rule30.run y t) z := by
  induction t with
  | zero => exact h.2.1
  | succ t ih => exact steady h.1 ih

theorem sound (h : Packet y z p c) (t i : Nat) (r : i+t<9) :
    Rule30.run y t (z+↑i) =
      prediction (bits p c (y (z+7)) (y (z+8))) t i := by
  induction t generalizing i with
  | zero =>
    rw [prediction,bits,Rule30.run]
    split
    · exact h.2 _ (by assumption)
    rename_i s
    have a : 7≤span p := by cases p <;> decide
    rcases (show i=7 ∨ i=8 by omega) with rfl|rfl <;> rfl
  | succ t ih =>
    rw [Rule30.run,Rule30.step,prediction,stepBits,
      show z+↑i+1=z+↑(i+1 : Nat) by omega,ih _ (by omega),ih _ (by omega)]
    split
    · rename_i l
      have q := h.1.1
      rw [beyond h.1 _ _ (by omega),show (z+↑i-1)%2=0 by omega]
      rfl
    rw [show z+↑i-1=z+↑(i-1 : Nat) by omega,ih _ (by omega)]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Head
