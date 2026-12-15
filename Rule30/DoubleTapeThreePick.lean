import Rule30.DoubleTapeThreeBorrow
import Rule30.TwoFivePickScan

/-!
One stationary command scans interleaved fresh values X and Y.
The live label selects X on trit 1 and Y on trit 2. Both banks have
their own arithmetic identity, and a raw selector and borrow appear
at each digit. The loop decoder implements any four-entry trit table.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three
open Two.Feedback
open Five (Device)
open Five.Pick
open Borrow (pc attend position)
set_option Elab.async false

structure Pick where
  bits : Word
  enable : Bool → Bool
  route : Bool → Bool → State

namespace Pick

def encode (p : Pick) (s : Five.State) := label (decide (s=4)) (p.enable (decide (s=4)))
def decode (p : Pick) : Cards.Decoder := fun s =>
  p.route (decide (s=2 ∨ s=4)) (decide (s=1 ∨ s=4))
def amount (p : Pick) := value p.bits
def test (p : Pick) (q : Bool) := p.enable q && decide (p.amount q=0)
def next (p : Pick) (q : Bool) := p.route q (p.test q)
def loop (p : Pick) : Loop :=
  ⟨(Device.map p.encode).seq (serial p.bits),p.decode⟩
def op (p : Pick) : Op := .loop p.loop
def saved (p : Pick) (y : Row) := Control.Dense.load (Loop.rim p.loop.pad).tape (p.loop.rest y)
def slot (i : Nat) (r : Bool) := 2*i+(!r).toNat
def borrow (x : Row) (i : Nat) := attend x (2*i) 7
def incoming (p : Pick) (x : Row) := opened (Borrow.start x) p.bits.length
def written (p : Pick) (x : Row) := closed (Borrow.start x) p.bits.length

theorem enter (p : Pick) (q : Bool) : p.encode (Cards.label (pc q))=label q (p.enable q) := by
  cases q <;> rfl

theorem observe (p : Pick) (q b : Bool) : p.decode (label q b)=p.route q b := by
  cases q <;> cases b <;> rfl

theorem computed (p : Pick) (q : Bool) :
    p.loop.device.action (Cards.label (pc q))=label q (p.test q) := by
  rw [loop]
  dsimp only
  rw [Device.apply_seq,Device.apply_map,enter,serial_action,exact_borrow]
  rfl

theorem loop_next (p : Pick) (q : Bool) : p.op.next (pc q)=p.next q := by
  rw [op,Op.next,Loop.next,computed]
  exact p.observe q _

theorem cost (p : Pick) : p.loop.device.cost=10+8*p.bits.length := by
  rw [loop]
  dsimp only
  rw [Device.cost_seq,Device.cost_map,Five.Pick.cost]

theorem duration (p : Pick) :
    p.op.period=5758+7373*((8*p.bits.length-44+100)/101) := by
  rw [op,Op.period,Loop.period,Loop.blocks,cost,show 10+8*p.bits.length-54=
    8*p.bits.length-44 by omega]

theorem front (x : Row) (i : Nat) : attend x (2*i)=Recurrent.frame (Borrow.start x) (8*i) := by
  rw [attend,show 4*(2*i)=8*i by omega]

theorem here (x : Row) (i : Nat) (r : Bool) :
    attend x (slot i r)=bank (Recurrent.frame (Borrow.start x) (8*i)) r := by
  cases r
  · rw [slot,attend,show 4*(2*i+(!false).toNat)=8*i+4 by simp;omega,Recurrent.frame_add]
    rfl
  exact front x i

variable {x y : Row} {p : Pick} {q : Bool}

theorem loaded (l : Down x (p.loop.make y)) (h : Mode x (pc q)) :
    Five.Pick.Active (Borrow.start x) (p.saved y) p.bits q (p.enable q) := by
  have a := Loop.released l h
  have b := (Device.Live.split (d:=Device.map p.encode) (e:=serial p.bits) a).2
  rw [Device.cost_map,Device.apply_map,enter] at b
  exact b

structure Trace (p : Pick) (x : Row) (q : Bool) : Prop where
  loop : p.loop.Trace x (pc q)
  enable : borrow x 0=p.enable q
  opened : ∀ r, p.incoming x r=p.amount r
  balance : ∀ r, p.written x r+(spend r q (p.enable q)).toNat=
    p.amount r+2^p.bits.length*(spend r q (p.test q)).toNat
  result : borrow x p.bits.length=p.test q
  packet : Rule30.Packet.Has (attend x (2*p.bits.length)) 0 8 (Five.packet (label q (p.test q)))
  digit : ∀ (u : Word) (d : Digit) (v : Word), p.bits=u++(d::v) → ∀ r,
    let j := slot u.length r
    let b := spend r q (borrow x u.length)
    run x (Borrow.tick j) (Borrow.origin j+4)=decide (r=q) ∧
    (run x (Borrow.tick j) (Borrow.origin j+4) && run x (Borrow.tick j) (Borrow.origin j+7))=b ∧
    run x (Borrow.tick j) (Borrow.origin j-1)=(!(Five.Pick.bit d r)) ∧
    run x (Borrow.tick j+3) (Borrow.origin j+2)=(Five.Pick.bit d r ^^ b) ∧
    run x (Borrow.tick j+4) (Borrow.origin j+1)=(Five.Pick.bit d r ^^ b)
  output : Mode (run x p.op.period) (p.next q)

theorem send (l : Down x (p.loop.make y)) (h : Mode x (pc q)) :
    p.Trace x q ∧ Down (run x p.op.period) y ∧ Mode (run x p.op.period) (p.next q) := by
  obtain ⟨a,t,g⟩ := Loop.send l h
  have z := loaded l h
  have r : p.loop.next (pc q)=p.next q := p.loop_next q
  rw [r] at g
  refine ⟨⟨a,?_,fun r => (z.balance r).1,?_,?_,?_,?_,g⟩,t,g⟩
  · rw [borrow,front,Nat.mul_zero,Recurrent.frame_zero,z.start.2]
  · intro r
    have b := (z.balance r).2
    rw [exact_borrow] at b
    exact b
  · rw [borrow,front,z.flag.2];rfl
  · rw [front]
    have f := z.register.data
    rw [exact_borrow] at f
    exact f
  intro u d v eq r
  rw [eq] at z
  have w := z.suffix
  have e := w.digit r
  have pin (j : Int) : run x (Borrow.tick (slot u.length r)) (Borrow.origin (slot u.length r)+j)=
      attend x (slot u.length r) j := by
    simpa only [run,Nat.add_zero] using (position x (slot u.length r) 0 j).symm
  dsimp only
  rw [borrow,front,w.start.2,Int.sub_eq_add_neg,pin,pin,pin,←position,←position,here]
  exact e

theorem Trace.untouched (a : p.Trace x q) : p.written x (!q)=p.amount (!q) := by
  have z := a.balance (!q)
  cases q <;> simpa [spend] using z

theorem Trace.selected (a : p.Trace x q) :
    p.written x q+(p.enable q).toNat=p.amount q+2^p.bits.length*(p.test q).toNat := by
  simpa [spend] using a.balance q

theorem live {s : Cycle.Stream} {i : Nat} (a : Cycle.Ready s i x (pc q)) (e : s i=p.op) :
    p.Trace x q ∧ Cycle.Ready s (i+1) (run x p.op.period) (p.next q) := by
  have l := a.prepared
  rw [e] at l
  exact p.send l a.2

theorem guarded {s : Cycle.Stream} {i m : Nat} (a : Safe.Site m s i x (pc q)) (e : s i=p.op) :
    p.Trace (run x (Safe.wait m)) q ∧
    Safe.Site m s (i+1) (run x (Safe.period m s i)) (p.next q) := by
  have u := a.leave.prepared
  rw [Safe.payload,e] at u
  have b := a.step.2
  rw [e,p.loop_next] at b
  exact ⟨(p.send u a.leave.2).1,b⟩

end Pick
end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three
