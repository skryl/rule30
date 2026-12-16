import Rule30.MovingReelRailRange

/-! Generate the controlling cell and the packet together. The
first operation accepts all eight initial triples. Both later
operations are permutations after the new control is consumed. -/
namespace Rule30.MovingReel
open CyclicScan
open ForwardLoom.Braid.Relay (test)
open Routing (Op)
open Routing.Op (LeftEq Pins readied)
open Packet (Has)

inductive Mint where
  | start
  | gate
  | carry
  deriving DecidableEq, Repr

def Mint.op : Mint → Op
  | .start => ⟨14,22,3298080,12⟩
  | .gate => ⟨14,22,601421,13⟩
  | .carry => ⟨14,22,240682,13⟩

def Mint.control : Mint → Register → Bool
  | .carry, s => !s.c
  | _, s => s.answer

def Mint.packet : Mint → Register → Register
  | .start, _ => showBit true
  | _, s => ⟨false,s.a,!s.b⟩

abbrev Mint.legal (m : Mint) (s : Register) := m=.start ∨ s.ok=true
def Mint.take (m : Mint) (s : Register) := readPort (m.packet s) (!(m.control s))
def Mint.veto (m : Mint) (s : Register) := readPort (m.packet s) (m.control s)

def packed4 (a : Bool) (s : Register) := a.toNat+2*pins s.a s.b s.c

theorem Mint.packet_ok (m : Mint) (s : Register) (g : m.legal s) : (m.packet s).ok=true := by
  cases m <;> cases s <;> decide +revert

theorem Mint.take_ok (m : Mint) (s : Register) (g : m.legal s) : (m.take s).ok=true :=
  readPort.ok (m.packet_ok _ g) _

theorem Mint.veto_ok (m : Mint) (s : Register) (g : m.legal s) : (m.veto s).ok=true :=
  readPort.ok (m.packet_ok _ g) _

theorem Mint.necessary (m : Mint) (s : Register) (g : m.legal s) : m.take s≠m.veto s := by
  cases m <;> cases s <;> decide +revert

theorem Mint.initial (s : Register) : Mint.start.take s=showBit s.answer ∧
    Mint.start.veto s=showBit (!s.answer) := by
  cases s;decide +revert

theorem Mint.distinct (m : Mint) (u : m≠.start) (s t : Register)
    (g : s.ok=true) (h : t.ok=true) (l : m.take s=m.take t) : s=t := by
  cases m with
  | start => exact False.elim (u rfl)
  | gate => cases s;cases t;decide +revert
  | carry => cases s;cases t;decide +revert

theorem Mint.op_shape (m : Mint) : m.op.width=22 ∧ m.op.ticks=14 := by cases m <;> decide

set_option maxRecDepth 5000 in
set_option maxHeartbeats 6000000 in
theorem Mint.safe (m : Mint) : m.op.Safe := by
  cases m <;> exact Twin.protectedOp (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5500000 in
theorem Mint.issueTest (m : Mint) (s : Register) (g : m.legal s) :
    ∀j : Fin 128, test m.op 3 4 (pins s.a s.b s.c)
      (packed4 (m.control s) (m.packet s)) j.val=true := by
  apply Twin.tested (k:=7) (by cases m <;> decide)
  cases m <;> cases s <;> decide +revert +kernel

theorem skirt.minted (v : Bool) (s : Register) (g : s.ok=true) :
    let r := readPort s (!v)
    ∀j : Fin 16,test skirt 4 3 (packed4 v s) (pins r.a r.b r.c) j.val=true := by
  cases s;decide +revert +kernel

end Rule30.MovingReel
