import Rule30.BobbinLogicReturnStack

/-! Reading one register while retaining another. An active group of
five zeros becomes one. A single extra zero changes the phases of the
program selectors. The passive register survives both histories. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Stack
open Drift (Sends convert)
open Reel (ticks)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

structure Path where
  before : Tape
  window : Bool → Tape
  after : Bool → Tape

def Path.trace (p : Path) (b : Bool) := p.before ++ p.window b ++ p.after b

def caller : Path := ⟨0::initial,first,rest⟩
def operand : Path := ⟨4::lead,second,fun b => (target b).dropLast ++ [0]⟩
def reply : Path := ⟨initial,first,fun b => rest b ++ [0]⟩

theorem closed (b : Bool) : 0::reply.trace b=caller.trace b++[0] := by
  cases b <;> rfl

theorem active_unit (b : Bool) :
    Sends (operand.trace b) (ticks 0 5) (operand.trace b) [0] := by
  apply Reel.sound
  cases b <;> decide +kernel

theorem active_extra (b : Bool) :
    Sends (operand.trace b) (ticks 0 b.toNat) (reply.trace b) [] := by
  apply Reel.sound
  cases b <;> decide +kernel

theorem active (b : Bool) (m : Nat) :
    Sends (operand.trace b) (ticks 0 (5*m+b.toNat)) (reply.trace b) (ticks 0 m) := by
  have f : Sends (operand.trace b) (ticks 0 (5*m)) (operand.trace b) (ticks 0 m) := by
    rw [ticks,Action.rep.mul]
    exact Scale.copies (active_unit b) m
  have h := f.join (active_extra b)
  rw [List.append_nil] at h
  rw [Reel.ticks_add]
  exact h

def standby (b : Bool) : Tape :=
  if b then [2,4,1,2,3,0,1] else [1,0,1,4,1,0,1]

def neutral (b : Bool) : Tape :=
  if b then [4,4,4,4,4,4,4,4,4,4,4,3,3,0] else [4]

/-- The spare may sit before or after the active register. The
phase change arrives one sweep earlier on the downstream side. -/
def spare (front : Bool) : Path :=
  ⟨List.replicate (if front then 14 else 13) 0,standby,fun b =>
    neutral b ++ List.replicate ((if front then 29 else 30) - (neutral b).length) 0⟩

theorem stable (front b : Bool) :
    Sends ((spare front).trace b) [0] ((spare front).trace b) [0] := by
  apply Reel.sound
  cases front <;> cases b <;> decide +kernel

theorem passive (front b : Bool) (n : Nat) :
    Sends ((spare front).trace b) (ticks 0 n) ((spare front).trace b) (ticks 0 n) :=
  Reel.copies (stable front b) n

def fromMode : Tape :=
  [0,0,0,1,1,1,1,0,0,0,0,3,4,1,3,2,0,0,0,1,2,2,0,0,3,3,4,3,1,2,2,2,2,1,1,4,1,0,1,1,1]

def toStandby := fromMode ++ west.take 32
def fromStandby := west.drop 32

theorem rewind (b : Bool) : Sends (mode b) fromMode (first b) [] := by
  apply Reel.sound
  cases b <;> decide +kernel

theorem park (b : Bool) : Sends (mode b) toStandby (standby b) [] := by
  apply Reel.sound
  cases b <;> decide +kernel

theorem resume (b : Bool) : Sends (standby b) fromStandby (mode b) [] := by
  apply Reel.sound
  cases b <;> decide +kernel

def edge (s t : Path) (l r a c : Tape) :=
  convert s.before t.before
    (l ++ packet (convert (s.after false) (t.after false) a)
                 (convert (s.after true) (t.after true) c) ++ r)

theorem link {s t : Path} {l r : Tape} (a c : Tape) (b : Bool)
    (hl : Sends (s.window b) l (mode b) [])
    (hr : Sends (mode b) r (t.window b) [])
    (hi : s.before.length=t.before.length)
    (ho : (s.after b).length=(t.after b).length) :
    Sends (s.trace b) (edge s t l r a c) (t.trace b) (if b then c else a) := by
  have mid (x y : Tape) : Sends (mode b) (packet x y) (mode b) (if b then y else x) := by
    cases b
    · exact left x y
    · exact right x y
  have g := (hl.join (mid (convert (s.after false) (t.after false) a)
    (convert (s.after true) (t.after true) c))).join hr
  rw [List.nil_append,List.append_nil] at g
  have f := (Drift.realizes s.before t.before _ hi).thenRun g
  cases b <;> exact f.thenRun (Drift.realizes _ _ _ ho)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Stack
