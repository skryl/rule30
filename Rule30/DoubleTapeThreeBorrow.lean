import Rule30.DoubleTapeThreeSignal
import Rule30.TwoFivePairBorrow

/-!
A read-once conditional subtraction with two live program labels.
One lower tape implements both labels, including all label-dependent
enable choices. At the end a four-way table may choose either active
label or the distinguished halt trit.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three
open Two.Feedback Control
open Five (Device)
open Five.PairLatch
set_option Elab.async false

structure Borrow where
  bits : List Bool
  enable : Bool → Bool
  route : Bool → Bool → State

namespace Borrow

def pc (q : Bool) : State := if q then 1 else 2
def encode (p : Borrow) (s : Five.State) := label (decide (s=4)) (p.enable (decide (s=4)))
def decode (p : Borrow) : Cards.Decoder := fun s =>
  p.route (decide (s=2 ∨ s=4)) (decide (s=3 ∨ s=4))
def amount (p : Borrow) := value p.bits
def test (p : Borrow) (q : Bool) := p.enable q && decide (p.amount=0)
def next (p : Borrow) (q : Bool) := p.route q (p.test q)
def loop (p : Borrow) : Loop :=
  ⟨(Device.map p.encode).seq (serial p.bits),p.decode⟩
def op (p : Borrow) : Op := .loop p.loop
def saved (p : Borrow) (y : Row) := Dense.load (Loop.rim p.loop.pad).tape (p.loop.rest y)
def start (x : Row) := Recurrent.frame (Cards.port x 3) 10
def tick (i : Nat) := 169+52*i
def origin (i : Nat) : Int := -80-24*↑i
def attend (x : Row) (i : Nat) := Recurrent.frame (start x) (4*i)
def borrow (x : Row) (i : Nat) := !(attend x i 3)
def incoming (p : Borrow) (x : Row) := opened (start x) p.bits.length
def written (p : Borrow) (x : Row) := closed (start x) p.bits.length

theorem enter (p : Borrow) (q : Bool) : p.encode (Cards.label (pc q))=label q (p.enable q) := by
  cases q <;> rfl

theorem observe (p : Borrow) (q b : Bool) : p.decode (label q b)=p.route q b := by
  cases q <;> cases b <;> rfl

theorem computed (p : Borrow) (q : Bool) :
    p.loop.device.action (Cards.label (pc q))=label q (p.test q) := by
  rw [loop]
  dsimp only
  rw [Device.apply_seq,Device.apply_map,enter,serial_action,exact_borrow]
  rfl

theorem loop_next (p : Borrow) (q : Bool) : p.op.next (pc q)=p.next q := by
  rw [op,Op.next,Loop.next,computed]
  exact p.observe q _

theorem cost (p : Borrow) : p.loop.device.cost=10+4*p.bits.length := by
  rw [loop]
  dsimp only
  rw [Device.cost_seq,Device.cost_map,Five.PairLatch.cost]

theorem duration (p : Borrow) :
    p.op.period=5758+7373*((4*p.bits.length-44+100)/101) := by
  rw [op,Op.period,Loop.period,Loop.blocks,cost,show 10+4*p.bits.length-54=
    4*p.bits.length-44 by omega]

theorem position (x : Row) (i t : Nat) (j : Int) :
    run (attend x i) t j=run x (tick i+t) (origin i+j) := by
  rw [attend,start,Cards.port,←Recurrent.frame_add,←Recurrent.frame_add,
    show tick i=13*(3+(10+4*i)) by unfold tick;omega,Rule30.run_add]
  change run (fun k => run (shift x (-2)) (13*(3+(10+4*i)))
      (k-6*↑(3+(10+4*i):Nat))) t j=_
  rw [Recurrent.translate,show shift x (-2)=(fun k => x (k-2)) by rfl,←Rule30.run_add,←Rule30.run_add,Recurrent.translate]
  congr 1
  unfold origin
  omega

variable {x y : Row} {p : Borrow} {q : Bool}

theorem loaded (l : Down x (p.loop.make y)) (h : Mode x (pc q)) :
    Five.PairLatch.Active (start x) (p.saved y) p.bits q (p.enable q) := by
  have a := Loop.released l h
  have b := (Device.Live.split (d:=Device.map p.encode) (e:=serial p.bits) a).2
  rw [Device.cost_map,Device.apply_map,enter] at b
  exact b

theorem suffix {q b : Bool} {u v : List Bool}
    (a : Five.PairLatch.Active x y (u++v) q b) :
    Five.PairLatch.Active (Recurrent.frame x (4*u.length)) y v q (terminal u b) := by
  induction u generalizing x b with
  | nil => rwa [List.length_nil,Nat.mul_zero,Recurrent.frame_zero,terminal]
  | cons d u ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm,Recurrent.frame_add,terminal]
    exact ih a.next

structure Trace (p : Borrow) (x : Row) (q : Bool) : Prop where
  loop : p.loop.Trace x (pc q)
  enable : borrow x 0=p.enable q
  opened : p.incoming x=p.amount
  balance : p.written x+(p.enable q).toNat=p.amount+2^p.bits.length*(p.test q).toNat
  result : borrow x p.bits.length=p.test q
  packet : Rule30.Packet.Has (attend x p.bits.length) 0 8 (Five.packet (label q (p.test q)))
  digit : ∀ (u : List Bool) (d : Bool) (v : List Bool), p.bits=u++(d::v) →
    let i := u.length
    let b := borrow x i
    run x (tick i) (origin i-1)=(!d) ∧
    run x (tick i+3) (origin i+2)=(d ^^ b) ∧
    run x (tick i+4) (origin i+1)=(d ^^ b) ∧
    borrow x (i+1)=Five.PairLatch.chain d b
  output : Mode (run x p.op.period) (p.next q)

theorem send (l : Down x (p.loop.make y)) (h : Mode x (pc q)) :
    p.Trace x q ∧ Down (run x p.op.period) y ∧ Mode (run x p.op.period) (p.next q) := by
  obtain ⟨a,t,g⟩ := Loop.send l h
  have z := loaded l h
  have r : p.loop.next (pc q)=p.next q := p.loop_next q
  rw [r] at g
  obtain ⟨e,b⟩ := z.balance
  rw [exact_borrow] at b
  have f := z.register.data
  rw [exact_borrow] at f
  refine ⟨⟨a,?_,e,b,?_,f,?_,g⟩,t,g⟩
  · rw [borrow,attend,Nat.mul_zero,Recurrent.frame_zero,z.start,Bool.not_not]
  · rw [borrow,attend,z.flag,Bool.not_not];rfl
  intro u d v eq
  rw [eq] at z
  have w := suffix z
  obtain ⟨e,c,j,k⟩ := w.digit
  rw [←show attend x u.length=Recurrent.frame (start x) (4*u.length) by rfl] at e c j
  have be : borrow x u.length=terminal u (p.enable q) := by
    rw [borrow,attend,w.start,Bool.not_not]
  dsimp only
  rw [be]
  have pin := position x u.length 0 (-1)
  rw [run,Nat.add_zero,←Int.sub_eq_add_neg] at pin
  refine ⟨pin.symm.trans e,
    (position x u.length 3 2).symm.trans c,(position x u.length 4 1).symm.trans j,?_⟩
  rw [borrow,attend,Nat.mul_succ,Recurrent.frame_add,k,Bool.not_not]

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

end Borrow
end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three
