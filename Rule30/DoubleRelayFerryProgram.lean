import Rule30.DoubleRelayChoiceCurrent

/-!
Consume pairs until the first unpaired operand. Then transfer that
entire surplus into the emptied register. The increment direction
is a live instruction choice. During transfer, the same tape supports
both choices regardless of the amounts in the two registers.
-/
namespace Rule30.Two.Ferry

inductive PC
  | first (yFirst : Bool)
  | second (yFirst zero : Bool)
  | pay (toY : Bool)
  | move (toY : Bool)
  | stop
  | sink
  deriving DecidableEq, Repr

def dec (g : Bool) (nz z : PC) : Instr PC := if g then .decY nz z else .decX nz z
def endPC (g : Bool) : PC := if g then .sink else .stop

def program : PC → Instr PC
  | .first g => dec g (.second g false) (.second g true)
  | .second g z => dec (!g) (if z then .pay g else .first (!g))
      (if z then endPC g else .pay (!g))
  | .pay g => if g then .incY (.move g) else .incX (.move g)
  | .move g => dec (!g) (.pay g) (endPC g)
  | .stop => .halt
  | .sink => .decX .sink .sink

/-- r denotes the amount left to transfer, q the accumulated credit.
The live direction g tells which physical register receives q. -/
inductive Job
  | pair (x y : Nat)
  | send (r q : Nat)
  deriving DecidableEq, Repr

namespace Job

def left : Job → Nat
  | .pair x y => max x y
  | .send r _ => r

def next : Job → Job
  | .pair (x+1) (y+1) => .pair x y
  | .pair 0 y => .send (y-1) 1
  | .pair x 0 => .send (x-1) 1
  | .send r q => .send (r-1) (q+1)

def source : Job → Bool → Config PC
  | .pair x y,g => ⟨.first g,x,y⟩
  | .send r q,g => ⟨.move g, if g then r else q, if g then q else r⟩

def pick : Job → Bool → Bool
  | .pair x y,g => Choice.select x y g
  | .send _ _,g => g

def accepts : Job → Bool → Prop
  | .pair x y,g => Choice.accepts x y g
  | .send _ _,g => g=false

def credit : Job → Nat
  | .pair _ _ => 0
  | .send _ q => q

def pays : Job → Bool
  | .pair x y => decide (x=0 ∨ y=0)
  | .send _ _ => true

def due (j : Job) (g : Bool) : Config PC :=
  ⟨.pay g, if g then j.left-1 else j.credit, if g then j.credit else j.left-1⟩

def finish (j : Job) (g : Bool) : Config PC :=
  ⟨endPC g, if g then 0 else j.credit, if g then j.credit else 0⟩

theorem lower (j : Job) : j.next.left=j.left-1 := by
  cases j with
  | send => rfl
  | pair x y => cases x <;> cases y <;> simp [next,left] <;> omega

theorem acceptable (j : Job) (g : Bool) (h : 0<j.left) :
    j.next.accepts (j.pick g) ↔ j.accepts g := by
  cases j with
  | send => rfl
  | pair x y =>
    cases x <;> cases y
    · contradiction
    · cases g <;> simp [next,accepts,pick,Choice.select,Choice.accepts]
    · cases g <;> simp [next,accepts,pick,Choice.select,Choice.accepts]
    exact Choice.accepts_next _ _ _ h

theorem empty (j : Job) (g : Bool) (h : j.left=0) : j.accepts g ↔ g=false := by
  cases j with
  | send => rfl
  | pair x y =>
    change max x y=0 at h
    obtain ⟨rfl,rfl⟩ : x=0 ∧ y=0 := by omega
    simp [accepts,Choice.accepts]

theorem paid (j : Job) (g : Bool) (h : j.pays=true) :
    Two.step program (j.due g)=j.next.source g := by
  cases j with
  | send => cases g <;> rfl
  | pair x y =>
    cases x <;> cases y <;> cases g <;> first | rfl | contradiction

theorem send_one (r q : Nat) (g : Bool) :
    Two.step program ((send (r+1) q).source g)=(send (r+1) q).due g := by
  cases g <;> rfl

theorem send_end (q : Nat) (g : Bool) :
    Two.step program ((send 0 q).source g)=(send 0 q).finish g := by cases g <;> rfl

end Job

def second (x y : Nat) (g : Bool) :=
  Two.step program ((Job.pair x y).source g)

theorem ordinary (x y : Nat) (g : Bool) :
    Two.step program (second (x+1) (y+1) g)=
      (Job.pair x y).source ((Job.pair (x+1) (y+1)).pick g) := by
  cases g <;> rfl

theorem unpaired (x y : Nat) (g : Bool) (p : 0<max x y) (u : x=0 ∨ y=0) :
    Two.step program (second x y g)=
      (Job.pair x y).due ((Job.pair x y).pick g) := by
  cases x <;> cases y <;> cases g <;> first | rfl | omega

theorem terminal (g : Bool) :
    Two.step program (second 0 0 g)=(Job.pair 0 0).finish g := by cases g <;> rfl

theorem sink (q : Nat) : Two.step program ⟨.sink,0,q⟩=⟨.sink,0,q⟩ := rfl

end Rule30.Two.Ferry
