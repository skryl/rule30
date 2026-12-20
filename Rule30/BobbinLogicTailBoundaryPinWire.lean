import Rule30.BobbinLogicTailBoundaryPinBit

/-! The input and the rear request are single raw cells. A live
connection must provide the queue head at the former and use the latter
to steer low insertion. The body of a command is independent of the
current bit. Its continuation may still contain future inputs. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Boundary.Four
open Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair
open Relay.Shadow.Control (drop)
open RingScan (steps steps_add)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 2200000

namespace Pin

def armed (x : Cell) := x.2.headD false && decide (x.1.mode=0)
def input (x : RingScan.Tape) (n j : Nat) := steps x (523*j) (n+783*j)
def gate (x : RingScan.Tape) (n j : Nat) := !steps x (523*j+7) (n+783*j+6)

def rear (v : Pins) (b f : Bool) : Pins :=
  ⟨v.pos+1,if f then v.pc+1 else v.pc,
    v.data.tail++((if f then pad v.pc else [])++if b then birth v.pos else [])⟩

def signal (v : Pins) (f : Bool) := decide (f=true ∧ v.pc=1 ∧ v.pos≠1)

def Placed (x : RingScan.Tape) (n : Nat) (v : Cell) :=
  Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Mark x n (label (BoundaryPin.encode v.1.mode))

def Body (x : RingScan.Tape) (n : Nat) (p : Digit) :=
  ∃s,∀j,0<j → drop x n j=BoundaryPin.slot p false s j

theorem atHead {x : RingScan.Tape} {n : Nat} {p : Digit} (d : Body x n p) :
    ∃s,drop x n=BoundaryPin.slot p (x n) s := by
  obtain ⟨s,t⟩ := d
  refine ⟨s,?_⟩
  funext j
  rw [BoundaryPin.selectPin]
  cases j with
  | zero => rfl
  | succ j => exact t _ (by omega)

theorem step {x : RingScan.Tape} {n : Nat} {v : Cell}
    (r : 2≤n) (g : Placed x n v) (a : Body x n v.1.pos)
    (q : v.2≠[]) (b : x n=v.2.headD false) :
    BoundaryPin.low x n=armed v ∧
    Placed (steps x 523) (n+783) (next v) ∧
    rear (pins v) (x n) (BoundaryPin.low x n)=pins (next v) ∧
    signal (pins v) (BoundaryPin.low x n)=read v := by
  obtain ⟨s,d⟩ := atHead a
  obtain ⟨_,e,h,_⟩ := BoundaryPin.step (i:=v.1.mode) _ r g d
  rw [b] at h e ⊢
  rw [e]
  obtain ⟨⟨p,z,i⟩,_|⟨w,u⟩⟩ := v
  · contradiction
  refine ⟨rfl,h,?_,?_⟩
  · cases w <;> simp [rear,pins,next,tick,emit]
  · simp [pins,signal,read,flag,and_assoc]

structure Supply (x : RingScan.Tape) (n : Nat) (v : Nat → Pins) (m t : Nat) : Prop where
  room : 2≤n
  start : Placed x n (enter (init m))
  seed : v 0=pins (enter (init m))
  body : ∀j,j≤t → Body (steps x (523*j)) (n+783*j) (v j).pos
  head : ∀j,j≤t → input x n j=(v j).data.headD false
  write : ∀j,j<t → v (j+1)=rear (v j) (input x n j) (gate x n j)

variable {x : RingScan.Tape} {n m k t : Nat} {v : Nat → Pins}

theorem live {a : Cell} (h : read (run a t)=true) (j : Nat) (l : j≤t) :
    (run a j).2≠[] := by
  intro e
  have stuck (b : Cell) (d : b.2=[]) (u : Nat) : read (run b u)=false := by
    obtain ⟨c,w⟩ := b
    change w=[] at d
    subst w
    induction u with
    | zero => rfl
    | succ u ih => exact ih
  rw [show t=j+(t-j) by omega,run.add,stuck _ e] at h
  contradiction

theorem Supply.correct (h : Supply x n v m t)
    (f : read (run (enter (init m)) t)=true) (j : Nat) (l : j≤t) :
    let a := run (enter (init m)) j
    v j=pins a ∧ gate x n j=armed a ∧ signal (v j) (gate x n j)=read a := by
  let a := enter (init m)
  have e (r : Nat) (d : r≤t) :
      v r=pins (run a r) ∧ Placed (steps x (523*r)) (n+783*r) (run a r) := by
    induction r with
    | zero => exact ⟨h.seed,h.start⟩
    | succ r ih =>
      obtain ⟨s,g⟩ := ih (by omega)
      have c := h.body r (by omega)
      have b := h.head r (by omega)
      rw [s] at b c
      obtain ⟨_,u,k,_⟩ := step (by have := h.room;omega) g c (live f _ (by omega)) b
      rw [h.write _ (by omega),s,run.add,input,gate,steps_add,Nat.mul_succ,Nat.mul_succ,
        steps_add,←Nat.add_assoc]
      exact ⟨k,u⟩
  obtain ⟨s,g⟩ := e j l
  have b := h.head j l
  have c := h.body j l
  rw [s] at b c
  obtain ⟨f,_,_,y⟩ := step (by have := h.room;omega) g c (live f _ l) b
  refine ⟨s,?_,?_⟩
  · rw [gate,steps_add];exact f
  · rw [s,gate,steps_add];exact y

theorem wire (r : m%5≠0)
    (h : Supply x n v (5^k*m) (instant (init (5^k*m)) k)) :
    let t := instant (init (5^k*m)) k
    (∀j,j<t → signal (v j) (gate x n j)=false) ∧
    signal (v t) (gate x n t)=true ∧ (v t).pos=1+phase m := by
  obtain ⟨a,b,c⟩ := firstHit k m r
  obtain ⟨e,_,g⟩ := h.correct b _ (Nat.le_refl _)
  exact ⟨fun j l => (h.correct b j (Nat.le_of_lt l)).2.2.trans (a j l),g.trans b,
    (congrArg Pins.pos e).trans c⟩

end Pin

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Boundary.Four
