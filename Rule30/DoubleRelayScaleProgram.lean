import Rule30.DoubleRelayFerry

/-!
A common DECJZ X instruction is reached with the surplus on one
side or the other. The X-positive path copies the surplus to Y.
The X-zero path doubles the surplus while transferring it to X.
-/
namespace Rule30.Two.RelayScale

inductive PC
  | first (yFirst : Bool)
  | second (yFirst zero : Bool)
  | pay (toY : Bool)
  | move (toY : Bool)
  | branch
  | copy
  | takeX
  | takeY
  | twice
  | again
  | stop
  | sink
  deriving DecidableEq, Repr

def dec (g : Bool) (nz z : PC) : Instr PC := if g then .decY nz z else .decX nz z

def program : PC → Instr PC
  | .first g => dec g (.second g false) (.second g true)
  | .second g z => dec (!g) (if z then .pay g else .first (!g))
      (if z then (if g then .sink else .stop) else .pay (!g))
  | .pay g => if g then .incY (.move g) else .incX (.move g)
  | .move g => dec (!g) (.pay g) .branch
  | .branch => .decX .copy .takeY
  | .copy => .incY .takeX
  | .takeX => .decX .copy .stop
  | .takeY => .decY .twice .sink
  | .twice => .incX .again
  | .again => .incX .takeY
  | .stop => .halt
  | .sink => .decY .sink .sink

def up (x y : Nat) := x+(x-y)
def down (x y : Nat) := x-(x-y)/2

/-- The first transfer has r units left to debit and q+1 already
received. The second has r left and u+1 units already processed. -/
inductive Task
  | pair (x y : Nat)
  | send (r q : Nat)
  | scale (r u : Nat)
  deriving DecidableEq, Repr

namespace Task

def raw : Task → Ferry.Job
  | .pair x y => .pair (up x y) (up y x)
  | .send r q => .send (2*r+q+1) (q+1)
  | .scale r u => .send r (r+2*u+2)

def decode : Ferry.Job → Task
  | .pair x y => .pair (down x y) (down y x)
  | .send r q =>
    if q≤r then .send ((r-q)/2) (q-1) else .scale r ((q-r)/2-1)

theorem recover (a : Task) : decode a.raw=a := by
  cases a <;> simp only [raw,decode,down,up] <;> first | congr 1 <;> omega | split <;> first | omega | congr 1 <;> omega

def next : Task → Task
  | .pair (x+1) (y+1) => .pair x y
  | .pair 0 y => .send (y-1) 0
  | .pair x 0 => .send (x-1) 0
  | .send (r+1) q => .send r (q+1)
  | .send 0 q => .scale q 0
  | .scale r u => .scale (r-1) (u+1)

theorem lower (a : Task) (h : 0<a.raw.left) : a.raw.next=a.next.raw := by
  cases a with
  | pair x y =>
    cases x with
    | zero =>
      cases y with
      | zero => contradiction
      | succ y =>
        rw [raw,show up 0 (y+1)=0 by simp [up],Ferry.Job.next,next,raw]
        unfold up;congr 1;omega
    | succ x =>
      cases y with
      | zero =>
        rw [raw,show up (x+1) 0=(2*x+1)+1 by unfold up;omega,
          show up 0 (x+1)=0 by simp [up],Ferry.Job.next,next,raw]
        congr 1;omega
        omega
      | succ y =>
        rw [raw,show up (x+1) (y+1)=up x y+1 by unfold up;omega,
          show up (y+1) (x+1)=up y x+1 by unfold up;omega,Ferry.Job.next,next,raw]
  | send r q => cases r <;> simp only [raw,next,Ferry.Job.next] <;> congr 1 <;> omega
  | scale r u =>
    change 0<r at h
    simp only [raw,next,Ferry.Job.next];congr 1 <;> omega

def source : Task → Bool → Config PC
  | .pair x y,g => ⟨.first g,x,y⟩
  | .send r q,g => ⟨.move g,if g then r else q+1,if g then q+1 else r⟩
  | .scale r u,g => if g then ⟨.takeY,2*u+2,r⟩ else ⟨.takeX,r,u+1⟩

def pays : Task → Bool
  | .pair _ _ => false
  | _ => true

/-- Increment instruction before this next launch. -/
def pending : Task → Bool → Config PC
  | .pair _ _,_ => ⟨.stop,0,0⟩
  | .send r q,g => ⟨.pay g,if g then r else q,if g then q else r⟩
  | .scale r u,g => if g then ⟨.twice,2*u,r⟩ else ⟨.copy,r,u⟩

def finish (a : Task) (g : Bool) : Config PC :=
  let u := a.raw.credit
  if g then ⟨.sink,u,0⟩ else ⟨.stop,0,u/2⟩

theorem paid (a : Task) (g : Bool) (p : a.pays=true) (h : (a.pending g).pc≠.twice) :
    Two.step program (a.pending g)=a.source g := by
  cases a <;> cases g <;> first | contradiction | rfl

theorem shift (a : Task) (g : Bool) (h : (a.pending g).pc=.twice) :
    Two.step program (Two.step program (a.pending g))=a.source g := by
  cases a <;> cases g <;> first | contradiction | rfl

end Task

def second (x y : Nat) (g : Bool) := Two.step program ((Task.pair x y).source g)

def branch (q : Nat) (g : Bool) : Config PC :=
  ⟨.branch,if g then 0 else q+1,if g then q+1 else 0⟩

theorem ordinary (x y : Nat) (g : Bool) :
    Two.step program (second (x+1) (y+1) g)=
      (Task.pair x y).source ((Task.pair (x+1) (y+1)).raw.pick g) := by
  have h : Choice.select (up (x+1) (y+1)) (up (y+1) (x+1)) g=(!g) := by
    cases g <;> simp [Choice.select,up]
  rw [Task.raw,Ferry.Job.pick,h]
  cases g <;> rfl

theorem unpaired (x y : Nat) (g : Bool) (p : 0<max x y) (u : x=0 ∨ y=0) :
    Two.step program (second x y g)=
      (Task.pair x y).next.pending ((Task.pair x y).raw.pick g) := by
  cases x <;> cases y <;> cases g <;> first | omega | rfl |
    simp [second,Two.step,program,dec,Task.source,Task.next,Task.pending,Task.raw,
      Ferry.Job.pick,Choice.select,up]

theorem terminal (g : Bool) :
    Two.step program (second 0 0 g)=(Task.pair 0 0).finish g := by cases g <;> rfl

theorem ended (u : Nat) (g : Bool) :
    Two.step program ((Task.scale 0 u).source g)=(Task.scale 0 u).finish g := by
  cases g <;> simp [Task.source,Two.step,program,Task.finish,Task.raw,Ferry.Job.credit]

theorem moved (q : Nat) (g : Bool) :
    Two.step program ((Task.send 0 q).source g)=branch q g := by cases g <;> rfl

theorem doubled (q : Nat) :
    Two.step program (Two.step program (branch q true))=(Task.scale q 0).pending true := rfl

end Rule30.Two.RelayScale
