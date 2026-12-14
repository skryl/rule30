import Rule30.WatchDuetAligned

/-!
An additional physical memory cell outside the two-register word.
At a store boundary the whole 42-bit register prefix has one common
value. A cell beyond that prefix supplies the next operand.
-/
namespace Rule30.Watched.Control.Motion.Vault

open Store FeedRail

/-- Each pattern leaves all more significant bits unrestricted. -/
structure Pattern where
  size : Nat
  bits : Nat
  deriving Repr, DecidableEq

def Pattern.has (p : Pattern) (x : Nat) := x%2^p.size=p.bits

inductive Slot
  | zero | one | changed | delayed | alternate | routed
  deriving DecidableEq, Repr

inductive View
  | low | high | masked | raised | switched
  deriving DecidableEq, Repr

def Slot.pattern : Slot → Pattern
  | .zero => ⟨74,0x2fb2efa90fc80073757⟩
  | .one => ⟨70,0x3f911050fc80073757⟩
  | .changed => ⟨74,0x2fb2efad0fc80073757⟩
  | .delayed => ⟨68,0x9621050fc80073757⟩
  | .alternate => ⟨60,0xb4890fc80073757⟩
  | .routed => ⟨70,0x123cd490fc80073757⟩

def View.pattern : View → Pattern
  | .low => ⟨72,0xf5e9366eb3397c353f⟩
  | .high => ⟨75,0x534c28d779b397c353f⟩
  | .masked => ⟨66,0x100e3beb3397c353f⟩
  | .raised => ⟨75,0x5f58ba0779b397c353f⟩
  | .switched => ⟨72,0xf5e9326eb3397c353f⟩

def Slot.bit : Slot → Bool
  | .zero | .alternate | .routed => false
  | .one | .changed | .delayed => true

def View.bit : View → Bool
  | .low | .masked | .switched => false
  | .high | .raised => true

def Slot.waited : Slot → Slot
  | .changed => .delayed
  | s => s

def Slot.load : Slot → Bool → View
  | .zero, _ | .alternate, _ | .routed, _ => .low
  | .one, true => .high
  | .changed, true | .delayed, true => .raised
  | _, false => .masked

def View.save : View → Slot
  | .low | .masked => .one
  | .high => .zero
  | .raised => .alternate
  | .switched => .routed

def turns : Nat → Program
  | 0 => []
  | n+1 => Duet.packet .turn ++ turns n

def hold := turns 8
def stroke := stage 44 15370989546879 0 0 11
def mask (b : Bool) := turns (if b then 0 else 2)

def cert (p q : Pattern) (cmd : Program) (limit : Nat) :=
  check limit q.size (· == q.bits) cmd ⟨p.size,[p.bits]⟩

def Effect (p q : Pattern) (cmd : Program) :=
  ∀ {x : Nat}, p.has x → legal cmd x=true ∧ q.has (result cmd x)

theorem checked {p q : Pattern} {cmd : Program} {limit : Nat}
    (a : cert p q cmd limit=true) : Effect p q cmd := by
  intro x h
  obtain ⟨b,c⟩ := sound (x:=x) (p:=⟨p.size,[p.bits]⟩) (List.mem_singleton.mpr h) a
  exact ⟨b,beq_iff_eq.mp c⟩

@[simp] theorem Slot.waited_bit (s : Slot) : s.waited.bit=s.bit := by cases s <;> rfl
@[simp] theorem Slot.load_bit (s : Slot) (b : Bool) :
    (s.load b).bit=(s.bit && b) := by cases s <;> cases b <;> rfl

theorem Slot.save_bit (s : Slot) (b : Bool) :
    (s.load b).save.bit=(!(s.bit && b)) := by cases s <;> cases b <;> rfl

end Rule30.Watched.Control.Motion.Vault
