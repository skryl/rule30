import Rule30.QuickLifetimeSampleInput

/-!
Three commands of equal duration. Every command reads the same
register and returns it to the same format. Two stationary detectors
distinguish the two results of an output command.
-/
namespace Rule30.Quick.Seven.Mixer
open Lifetime (InBox Box)
open Decade (Rail Schedule Accepts packed)
open Sampler (front rear)

inductive Op where
  | sample
  | emit
  | clear
  deriving DecidableEq

def Op.schedule : Op → Schedule
  | .sample => Sampler.schedule
  | .emit => fun d => ((0x2ffadff5e69965:Nat).testBit d,(0x10002106082:Nat).testBit d)
  | .clear => fun d => ((0x2ffadff5bffff0:Nat).testBit d,(0x10002000008:Nat).testBit d)

def Op.update : Op → Bool → Bool → Bool
  | .sample, v, b => Sampler.nor v b
  | .emit, v, _ => !v
  | .clear, _, _ => false

def code (b : Bool) := if b then 3 else 16
def delay (b : Bool) := if b then 20 else 17

def mark : Bool → Detector
  | false => ⟨1,[false,false,false,false,true],by decide⟩
  | true => ⟨1,[true,true,false,false,false],by decide⟩

theorem fires (b : Bool) (r : Rail) (x : Nat) :
    (mark b).fires (packed r x) ↔ x%32=code b := by
  cases b
  · simpa [mark,code] using Lifetime.fires 0 5 16 (by decide) (by decide) r x
  · simpa [mark,code] using Lifetime.fires 0 5 3 (by decide) (by decide) r x

def Good (v : Bool) (x : Nat) := InBox x (front v 0)

theorem stored {v : Bool} {x : Nat} (h : Good v x) :
    x.testBit 6=v ∧ x.testBit 8=v := (Sampler.observe h (by decide)).1 rfl

def carry (o : Op) (x : Nat) := Decade.word x o.schedule 54
def sense (o : Op) (x : Nat) := (Decade.word x o.schedule 19).testBit 9
def answer (o : Op) (v : Bool) (x : Nat) := o.update v (sense o x)

structure Contract (o : Op) (v : Bool) (x : Nat) : Prop where
  legal : Accepts x o.schedule 54
  next : Good (answer o v x) (carry o x)
  alarm : ∀ b t, t<54 → (Decade.word x o.schedule t%32=code b ↔
    o=.emit ∧ v=b ∧ t=delay b)

end Rule30.Quick.Seven.Mixer
