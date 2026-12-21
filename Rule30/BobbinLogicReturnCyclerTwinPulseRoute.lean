import Rule30.BobbinLogicReturnCyclerTwinPulseFirst

/-! The emitter and the receiving bank exchange roles. Isolate the
emitter's next two sweeps, including its first surviving offspring,
independently of the size of the receiving bank. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Pulse
open Action (act below rep)
set_option Elab.async false

def residual (n t : Nat) := below (rep unit n) (drive t)
def reply (n t : Nat) := (send 1 (residual n t)).write
def body (n t : Nat) := send (reply n t) (residual n (t+1))

def odd : Nat → Bool
  | 0 => false
  | t+1 => !(odd t)

def pilot (b : Bool) : Tape := if b then [4] else [3,4]

def pairStart (q : Digit) (b : Bool) : Digit := if b then q+2 else q+3

def firstLabel (n t : Nat) := pairStart (reply n t) (odd t)

theorem grows (n t : Nat) :
    residual n (t+1)=(send 1 (residual n t)).ones := by
  rw [residual,tail,Action.below.append]
  rfl

theorem lead (t : Nat) : ∃v,below unit (drive (t+1))=pilot (odd t)++v := by
  induction t with
  | zero => exact ⟨[],rfl⟩
  | succ t ih =>
    obtain ⟨v,h⟩ := ih
    rw [tail,Action.below.append,h,Action.below,Action.below,send.append,pre,odd]
    cases odd t
    · exact ⟨0::(send 2 v).ones,rfl⟩
    exact ⟨(send 1 v).ones,rfl⟩

theorem pairOfPilot (q : Digit) (b : Bool) :
    (send q (pilot b)).ones=[pairStart q b,pairStart q b+1] := by decide +revert

theorem firstPair {n : Nat} (h : 0<n) (t : Nat) :
    ∃v,(body n t).ones=firstLabel n t::(firstLabel n t+1)::v := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨v,g⟩ := lead t
    have f : ∃v,residual (n+1) (t+1)=pilot (odd t)++v := by
      rw [residual,rep,Action.below.product,g,List.append_assoc]
      exact ⟨_,rfl⟩
    obtain ⟨w,b⟩ := f
    rw [body,b,send.append,pre,pairOfPilot]
    exact ⟨_,rfl⟩

theorem command (t m : Nat) : reply (width t*m) t=phaseOut t m := by
  rw [reply,residual,(scaled t m).2,write]
  rfl

theorem fired {n t : Nat} (k : Nat) (a : quiet n t) :
    let x := sourceWord k n
    read x (stamp x (t+1))=⟨reply n t,front k++residual n (t+1)⟩ := by
  obtain ⟨m,rfl⟩ := (test n t).mp a
  dsimp only
  rw [stamp,generation,snapshot,grows,residual,(scaled t m).2]
  change send 1 (front k++rep (profile t).labels m)=_
  rw [send.append,waiting,pre,reply,residual,(scaled t m).2]

theorem responds (q : Digit) (k : Nat) :
    send q (front k)=⟨q,rep [q+1] k⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change send q (2::front k)=_
    rw [send.cons]
    change pre [q+1] (send q (front k))=_
    rw [ih]
    rfl

theorem returnPath {n t : Nat} (k : Nat) (a : quiet n t) :
    let x := sourceWord k n
    read x (stamp x (t+2))=pre (rep [reply n t+1] k) (body n t) := by
  dsimp only
  rw [stamp,generation,fired k a,turn,send.append,responds]
  rfl

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Pulse
