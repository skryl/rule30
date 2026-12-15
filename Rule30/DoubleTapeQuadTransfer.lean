import Rule30.DoubleTapeQuadChannel

/-!
Two independent registers of arbitrary byte length. X makes three
attempts. Its live return selects exactly min(X,3) Y attempts. The
final phase gives the precise deficit of the second register.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad.Arithmetic
open Two.Feedback
open Five.Triple (Kind Flags)
open Five.PairLatch (value)
set_option Elab.async false

structure Job where
  x : Bank
  y : Bank

namespace Job

def n (u : Job) := u.x.n+u.y.n
def script (u : Job) : Stream := fun i =>
  if i<u.x.n then u.x.script .initial i else u.y.script .relay (i-u.x.n)
def request (u : Job) (q : State) := u.x.next .initial q
def result (u : Job) (q : State) := u.y.next .relay (u.request q)

theorem first (u : Job) : Channel.Fits u.script 0 u.x .initial := by
  intro j h
  rw [script,Nat.zero_add,if_pos h]

theorem second (u : Job) : Channel.Fits u.script u.x.n u.y .relay := by
  intro j _
  rw [script,if_neg (by omega),Nat.add_sub_cancel_left]

theorem period (u : Job) (i : Nat) : (u.script i).period=9170 := by
  rw [script]
  split <;> rw [Bank.period]

theorem asked (u : Job) (q : State) :
    (u.result q).val=3-((u.request q).val-u.y.amount) := u.y.relay _

theorem enough (u : Job) : u.result 3=3 ↔ min u.x.amount 3≤u.y.amount := by
  rw [result,Bank.success,request,Bank.initial]

variable {u : Job} {p : Stream} {n i : Nat} {c : Channel p n} {q : State} {x : Row}

def Prepared (u : Job) (p : Stream) (n : Nat) (i : Nat) :=
  i+u.n≤n ∧ Channel.Fits p i u.x .initial ∧ Channel.Fits p (i+u.x.n) u.y .relay

theorem prepared (u : Job) : u.Prepared u.script u.n 0 :=
  ⟨by omega,u.first,by rw [Nat.zero_add];exact u.second⟩

def delay (u : Job) (c : Channel p n) := c.time u.x+c.time u.y

theorem duration (u : Job) (c : Channel p n) : u.delay c=c.span*u.n := by
  rw [delay,Channel.time,Channel.time,←Nat.mul_add,Job.n]

structure Trace (u : Job) (c : Channel p n) (x : Row) (q : State) : Prop where
  left : u.x.trace .initial (c.rows x) q u.x.n
  middle : Mode (run x (c.time u.x)) (u.request q)
  right : u.y.trace .relay (c.rows (run x (c.time u.x))) (u.request q) u.y.n
  final : Mode (run x (u.delay c)) (u.result q)

theorem execute (h : c.Ready i x q) (g : u.Prepared p n i) :
    u.Trace c x q ∧ c.Ready (i+u.n) (run x (u.delay c)) (u.result q) := by
  have r := g.1
  rw [Job.n] at r
  obtain ⟨a,b⟩ := h.send g.2.1 (by omega)
  obtain ⟨z,k⟩ := b.send g.2.2 (by omega)
  rw [←run_add,Nat.add_assoc] at k
  exact ⟨⟨a,b.2,z,k.2⟩,k⟩

theorem Trace.values (a : u.Trace c x 3) :
    let atX := c.rows x
    let atY := c.rows (run x (c.time u.x))
    let req := Quad.read (run x (c.time u.x))
    let answer := Quad.read (run x (u.delay c))
    req.val=min u.x.amount 3 ∧
    answer.val=3-(req.val-u.y.amount) ∧
    u.x.word .initial atX Kind.source=u.x.bits ∧
    u.y.word .relay atY Kind.source=u.y.bits ∧
    (value (u.x.word .initial atX Kind.third)+3)%u.x.modulus=u.x.amount ∧
    (value (u.y.word .relay atY Kind.third)+req.val)%u.y.modulus=u.y.amount := by
  dsimp only
  rw [a.middle.readout,a.final.readout]
  exact ⟨u.x.initial,u.asked _,(Bank.words a.left).1,(Bank.words a.right).1,
    Bank.debited a.left,Bank.charged a.right⟩

theorem Trace.relay (a : u.Trace c x q) :
    (Quad.read (run x (u.delay c))).val=
      3-((Quad.read (run x (c.time u.x))).val-u.y.amount) := by
  rw [a.middle.readout,a.final.readout,u.asked]

def input (u : Job) (q : State) := Stream.input u.script q

theorem pin (u : Job) (j : Int) : u.input 0 j≠u.input 3 j ↔ j= -2 := Stream.single _ _

theorem start (u : Job) (q : State) :
    (Channel.plain u.script u.n).Ready 0 (u.input q) q := Stream.start _ _

theorem launched (u : Job) (q : State) : u.Trace (Channel.plain u.script u.n) (u.input q) q :=
  (execute (u.start q) u.prepared).1

theorem raw (u : Job) :
    let x := u.input 3
    let y := run x (9170*u.x.n)
    let t := run y (9170*u.y.n)
    (Quad.read y).val=min u.x.amount 3 ∧
    (Quad.read t).val=3-(min u.x.amount 3-u.y.amount) ∧
    (Quad.read t=3 ↔ min u.x.amount 3≤u.y.amount) := by
  have a := u.launched 3
  dsimp only
  rw [←run_add]
  change (Quad.read (run _ ((Channel.plain u.script u.n).time u.x))).val=_ ∧ _
  rw [a.middle.readout]
  have b : run (u.input 3) (9170*u.x.n+9170*u.y.n)=
      run (u.input 3) (u.delay (Channel.plain u.script u.n)) := rfl
  rw [b,a.final.readout,u.asked,request,Bank.initial]
  exact ⟨rfl,rfl,u.enough⟩

end Job
end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad.Arithmetic
