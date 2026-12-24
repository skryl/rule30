import Rule30.BobbinLogicTailPrimeEpochSwitchStripTrainLoop
import Rule30.Packet

/-! A nineteen-cell packet. It exposes the same collision interface
at tick eight and restores all controls after 256 ticks. The changed
data bit, a carry and a separate output remain in the next packet. -/
namespace Rule30.WriteChain.Strip.Head.Train.Rearm

structure Panel where
  enable : Bool
  data : Bool
  pin : Bool
  acc : Bool
  carry : Bool
  out : Bool
  deriving Repr, DecidableEq

namespace Panel

def word (p : Panel) : Word :=
  [p.out,p.carry,p.pin,p.acc,true,true,true,false,true,false,false,false,
    true,p.data,false,!p.enable,false,false,true]

def fire (p : Panel) := p.enable && !p.data

def command (p : Panel) := if p.fire then (!p.acc || p.pin)
  else if p.data && !p.enable then (p.acc ^^ p.pin) else false

def next (p : Panel) : Panel :=
  { p with acc := p.acc ^^ p.fire,
           carry := p.carry ^^ (p.acc && p.fire), out := p.out ^^ p.command }

def series (p : Panel) : Nat → Panel
  | 0 => p
  | n+1 => (series p n).next

theorem controls (p : Panel) (n : Nat) :
    (p.series n).enable=p.enable ∧ (p.series n).data=p.data ∧
    (p.series n).pin=p.pin := by
  induction n with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih => exact ih

theorem length (p : Panel) : p.word.length=19 := rfl

end Panel

def value (v : Word) := Plan.Packed.pack (atBit v) v.length

theorem exactValue (v : Word) (i : Nat) : (value v).testBit i=atBit v i := by
  rw [value,Plan.Packed.pack_bit]
  by_cases h : i<v.length
  · rw [decide_eq_true h,Bool.true_and]
  rw [empty_above _ (by omega),Bool.and_false]

def flight (a t : Nat) := Nat.rec (motive:=fun _ => Nat) a
  (fun _ v => Nat.xor v (Nat.lor (Nat.shiftRight v 1) (Nat.shiftRight v 2))) t

private theorem split (t a : Nat) :
    flight a (t+1)=flight (Plan.Packed.update 1 a) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change Plan.Packed.update 1 (flight a (t+1))=Plan.Packed.update 1 (flight _ t)
    rw [ih]

theorem flight_eq (a t : Nat) : flight a t=Packet.evolve a t := by
  induction t generalizing a with
  | zero => rfl
  | succ t ih => rw [split,Packet.evolve,ih]

def receiver (p : Panel) :=
  (flight (value p.word) 8 >>> 3) % 16

def label (p : Panel) : Word :=
  [p.acc ^^ p.enable,false,p.enable && p.data,!p.enable && p.data]

set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

private theorem four : ∀e d q s w t : Bool,
    let p := Panel.mk e d q s w t
    receiver p=value (label p) := by decide +kernel

private theorem full : ∀e d q s w t : Bool,
    let p := Panel.mk e d q s w t
    flight (value p.word) 256=value p.next.word := by decide +kernel

theorem arriving (p : Panel) : receiver p=value (label p) := by
  cases p
  exact four _ _ _ _ _ _

theorem later (p : Panel) :
    Packet.evolve (value p.word) 256=value p.next.word := by
  rw [←flight_eq]
  cases p
  exact full _ _ _ _ _ _

end Rule30.WriteChain.Strip.Head.Train.Rearm
