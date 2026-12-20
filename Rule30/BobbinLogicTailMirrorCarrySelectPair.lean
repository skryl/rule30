import Rule30.BobbinLogicTailMirrorCarrySelectJump

/-! A second independently sized population follows the decoder.
Both arms leave it intact at cursor zero. At other output cursors
the same decoder changes every digit of the second population. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Carry.Select
open Drift (Sends convert realizes)
open Action (rep)
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 700000

def path (b : Bool) := Gate.clock .zero++clock b
def border (b : Bool) (p : Digit) :=
  [4,1,4,4,Gate.cursor .zero b]++leaving b p

theorem interface (r : Bank) (f : Bool → State) :
    Sends (path r.low) (r.data++script f) (border r.low (f r.low).write)
      (ones r.units++(f r.low).ones) := by
  have a := (keep (Gate.retain .zero) r.units).join (Gate.drive .zero r.low)
  have c : Sends (Gate.stem .zero) (script f) [4,1,4,4] (launch f) :=
    realizes _ _ _ rfl
  have d : Sends [Gate.cursor .zero r.low] (launch f)
      [Gate.cursor .zero r.low] (view r.low (states f)) := by
    apply Sends.row
    cases r.low
    · exact direct _
    · exact alternate _
  have g := (keep (retain r.low) r.units).join (readMark r.low)
  have z := g.join (choose f r.low)
  rw [List.append_nil] at z
  exact (a.join (c.thenRun d)).thenRun z

theorem last (b : Bool) (p : Digit) :
    Sends (border b p) [2] (border b p) [p+2] := by
  apply Reel.sound
  cases b <;> decide +revert +kernel

def twos (n : Nat) := rep [2] n
def pair (r : Bank) (m : Nat) (f : Bool → State) :=
  State.mk 0 (r.data++script f++twos m)

def both (r : Bank) (m : Nat) (f : Bool → State) :=
  let q := (f r.low).write
  State.mk q ((ones r.units++(f r.low).ones)++rep [q+2] m)

theorem applyBoth (r : Bank) (m : Nat) (f : Bool → State) :
    turns (pair r m f) 9=both r m f := by
  have a := (interface r f).join (Scale.copies (last r.low (f r.low).write) m)
  have e := Scale.closes (p:=0) (q:=(f r.low).write)
    (a:=r.data++script f++rep [2] m) (i:=path r.low)
    (by rw [a.1];cases r.low <;> rfl)
  rw [a.2,show (path r.low).length=9 by cases r.low <;> rfl] at e
  exact e

structure Registers where
  west : Nat
  bit : Bool
  east : Nat
deriving DecidableEq, Repr

def Registers.data (s : Registers) (c : Tape) :=
  ones s.west++marker s.bit++c++twos s.east

def actions (f : Bool → Registers) (v : Bool → Tape) (b : Bool) :=
  State.mk 0 ((f b).data (v b))

def next (s : Registers) (f : Bool → Registers) : Registers :=
  ⟨s.west+(f s.bit).west,(f s.bit).bit,(f s.bit).east+s.east⟩

theorem updateBoth (s : Registers) (f : Bool → Registers) (v : Bool → Tape) :
    turns ⟨0,s.data (script (actions f v))⟩ 9=⟨0,(next s f).data (v s.bit)⟩ := by
  have h := applyBoth ⟨s.west,s.bit⟩ s.east (actions f v)
  rw [pair,both,actions] at h
  simpa only [Bank.data,Registers.data,next,ones_add,twos,rep.add,List.append_assoc] using h

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Carry.Select
