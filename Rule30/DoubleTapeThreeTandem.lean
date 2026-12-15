import Rule30.DoubleTapeThreeBorrow
import Rule30.TwoFiveTandemScan

/-!
Two debits on one word. The trit controls their initial borrows
independently. Their two final borrows form the routing address.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three
open Two.Feedback
open Five (Device)
open Five.PairLatch (value terminal)
open Five.Tandem
set_option Elab.async false

structure Tandem where
  bits : List Bool
  first : State → Bool
  second : State → Bool
  route : Bool → Bool → State

namespace Tandem

def index (s : Five.State) : State := if s=4 then 1 else if s=3 then 2 else 0
def encode (p : Tandem) (s : Five.State) := label (p.first (index s)) (p.second (index s))
def decode (p : Tandem) : Cards.Decoder := fun s =>
  p.route (decide (s=0 ∨ s=1)) (decide (s=1 ∨ s=4))
def intermediate (p : Tandem) (q : State) := subtract p.bits (p.first q)
def left (p : Tandem) (q : State) := terminal p.bits (p.first q)
def right (p : Tandem) (q : State) := terminal (p.intermediate q) (p.second q)
def next (p : Tandem) (q : State) := p.route (p.left q) (p.right q)
def loop (p : Tandem) : Loop :=
  ⟨(Device.map p.encode).seq (serial p.bits),p.decode⟩
def op (p : Tandem) : Op := .loop p.loop
def saved (p : Tandem) (y : Row) :=
  Control.Dense.load (Loop.rim p.loop.pad).tape (p.loop.rest y)
def tick (i : Nat) := 169+65*i
def origin (i : Nat) : Int := -80-30*↑i
def attend (x : Row) (i : Nat) := Recurrent.frame (Borrow.start x) (5*i)
def input (p : Tandem) (x : Row) := opened (Borrow.start x) p.bits.length
def middle (p : Tandem) (x : Row) := firstWord (Borrow.start x) p.bits.length
def output (p : Tandem) (x : Row) := secondWord (Borrow.start x) p.bits.length

theorem enter (p : Tandem) (q : State) :
    p.encode (Cards.label q)=label (p.first q) (p.second q) := by
  rw [encode,show index (Cards.label q)=q by decide +revert +kernel]

theorem observe (p : Tandem) (b c : Bool) : p.decode (label b c)=p.route b c := by
  cases b <;> cases c <;> rfl

theorem computed (p : Tandem) (q : State) :
    p.loop.device.action (Cards.label q)=label (p.left q) (p.right q) := by
  rw [loop]
  dsimp only
  rw [Device.apply_seq,Device.apply_map,enter,serial_action]
  rfl

theorem loop_next (p : Tandem) (q : State) : p.op.next q=p.next q := by
  rw [op,Op.next,Loop.next,computed]
  exact p.observe _ _

theorem cost (p : Tandem) : p.loop.device.cost=10+5*p.bits.length := by
  rw [loop]
  dsimp only
  rw [Device.cost_seq,Device.cost_map,Five.Tandem.cost]

theorem duration (p : Tandem) :
    p.op.period=5758+7373*((5*p.bits.length-44+100)/101) := by
  rw [op,Op.period,Loop.period,Loop.blocks,cost,show 10+5*p.bits.length-54=
    5*p.bits.length-44 by omega]

theorem position (x : Row) (i t : Nat) (j : Int) :
    run (attend x i) t j=run x (tick i+t) (origin i+j) := by
  rw [attend,Borrow.start,Cards.port,←Recurrent.frame_add,←Recurrent.frame_add,
    show tick i=13*(3+(10+5*i)) by unfold tick;omega,Rule30.run_add]
  change run (fun k => run (shift x (-2)) (13*(3+(10+5*i)))
      (k-6*↑(3+(10+5*i):Nat))) t j=_
  rw [Recurrent.translate,show shift x (-2)=(fun k => x (k-2)) by rfl,
    ←Rule30.run_add,←Rule30.run_add,Recurrent.translate]
  congr 1
  unfold origin
  omega

variable {x y : Row} {p : Tandem} {q : State}

theorem loaded (l : Down x (p.loop.make y)) (h : Mode x q) :
    Five.Tandem.Active (Borrow.start x) (p.saved y) p.bits (p.first q) (p.second q) := by
  have a := Loop.released l h
  have b := (Device.Live.split (d:=Device.map p.encode) (e:=serial p.bits) a).2
  rw [Device.cost_map,Device.apply_map,enter] at b
  exact b

structure Trace (p : Tandem) (x : Row) (q : State) : Prop where
  loop : p.loop.Trace x q
  initial : attend x 0 3=p.first q ∧ attend x 0 7=p.second q
  opened : p.input x=p.bits
  first : p.middle x=p.intermediate q
  second : p.output x=subtract (p.middle x) (p.second q)
  result : attend x p.bits.length 3=p.left q ∧ attend x p.bits.length 7=p.right q
  digit : ∀ (u : List Bool) (d : Bool) (v : List Bool), p.bits=u++(d::v) →
    let i := u.length
    let t := tick i
    let a := origin i
    let b := run x t (a+3)
    let c := run x t (a+7)
    let e := run x (t+3) (a+2)
    run x t (a-1)=d ∧ e=(d ^^ b) ∧
    run x (t+3) (a+3)=false ∧ run x (t+3) (a+4)=c ∧
    run x (t+4) (a+3)=(e ^^ c)
  returned : Mode (run x p.op.period) (p.next q)

theorem send (l : Down x (p.loop.make y)) (h : Mode x q) :
    p.Trace x q ∧ Down (run x p.op.period) y ∧ Mode (run x p.op.period) (p.next q) := by
  obtain ⟨a,t,g⟩ := Loop.send l h
  have z := loaded l h
  have r : p.loop.next q=p.next q := p.loop_next q
  rw [r] at g
  obtain ⟨j,e,k⟩ := z.words
  refine ⟨⟨a,?_,j,e,k,registers z.register,?_,g⟩,t,g⟩
  · rw [attend,Nat.mul_zero,Recurrent.frame_zero]
    exact z.start
  intro u d v eq
  rw [eq] at z
  have w := z.suffix
  have pin (j : Int) : run x (tick u.length) (origin u.length+j)=attend x u.length j := by
    simpa only [run,Nat.add_zero] using (position x u.length 0 j).symm
  dsimp only
  rw [Int.sub_eq_add_neg,pin,pin,pin,←position,←position,←position,←position,
    attend,w.start.1,w.start.2]
  exact Five.Tandem.digit w.first

theorem Trace.balance (a : p.Trace x q) :
    value (p.middle x)+(p.first q).toNat=value p.bits+2^p.bits.length*(p.left q).toNat ∧
    value (p.output x)+(p.second q).toNat=
      value (p.middle x)+2^p.bits.length*(p.right q).toNat := by
  rw [a.second,a.first]
  have k := Five.Tandem.balance (p.intermediate q) (p.second q)
  rw [show (p.intermediate q).length=p.bits.length from Five.Tandem.length _ _] at k
  exact ⟨Five.Tandem.balance _ _,k⟩

theorem Trace.flags (a : p.Trace x q) :
    attend x p.bits.length 3=(p.first q && decide (value p.bits=0)) ∧
    attend x p.bits.length 7=(p.second q && decide (value (p.middle x)=0)) := by
  rw [a.result.1,a.result.2,a.first]
  exact ⟨Five.PairLatch.exact_borrow _ _,Five.PairLatch.exact_borrow _ _⟩

theorem live {s : Cycle.Stream} {i : Nat} (a : Cycle.Ready s i x q) (e : s i=p.op) :
    p.Trace x q ∧ Cycle.Ready s (i+1) (run x p.op.period) (p.next q) := by
  have l := a.prepared
  rw [e] at l
  exact p.send l a.2

theorem guarded {s : Cycle.Stream} {i m : Nat} (a : Safe.Site m s i x q) (e : s i=p.op) :
    p.Trace (run x (Safe.wait m)) q ∧
    Safe.Site m s (i+1) (run x (Safe.period m s i)) (p.next q) := by
  have u := a.leave.prepared
  rw [Safe.payload,e] at u
  have b := a.step.2
  rw [e,p.loop_next] at b
  exact ⟨(p.send u a.leave.2).1,b⟩

end Tandem
end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three
