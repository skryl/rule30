import Rule30.WatchHeadCascadeFlight

/-!
Two more amounts use two independent lengths and two literal sites.
Their difference is 4(u−d)+X+Y. A physical NOR of X and Y travels
from the right. The left packet tests it at a fixed point. If the
lengths differ, the packet arrives before this signal can reach it.
-/
namespace Rule30.HeadCascade
open HeadCompare (writeX)
open Packet (Has)

def left (o : Int) (d : Nat) := o-↑(flight true d)
def right (o : Int) (u : Nat) := o+↑(flight true u)
def amountU (u : Nat) (x : Bool) := 4*u+1+x.toNat
def amountV (d : Nat) (y : Bool) := 4*d+1-y.toNat
def equal (u d : Nat) (x y : Bool) := decide (amountU u x=amountV d y)
def balances (u d : Nat) (x y : Bool) := (amountU u x,amountV d y)

theorem difference (u d : Nat) (x y : Bool) (h : d≤u) :
    amountU u x-amountV d y=4*(u-d)+x.toNat+y.toNat := by
  cases x <;> cases y <;> simp [amountU,amountV] <;> omega

theorem test (u d : Nat) (x y : Bool) :
    equal u d x y = if u=d then nor x y else false := by
  cases x <;> cases y <;> by_cases e : u=d <;>
    simp [equal,amountU,amountV,e,nor] <;> omega

theorem adjustment (u d : Nat) (x r : Bool) :
    let before := balances u d x false
    let after := balances u d (writeX x r) r
    (if r then after.1=before.1 ∧ after.2+1=before.2
     else after.2=before.2 ∧
       (if x then after.1+1=before.1 else after.1=before.1+1)) := by
  cases r <;> cases x <;> simp [balances,writeX,amountU,amountV] <;> omega

theorem updated (u d : Nat) (x r : Bool) :
    equal u d (writeX x r) r=(decide (u=d) && x && !r) := by
  rw [test]
  cases x <;> cases r <;> by_cases e : u=d <;> simp [e,writeX,nor]

structure Meter (v : Row) (o : Int) (u d : Nat) (k : Bool) : Prop where
  ordered : d≤u
  packet : Has v (left o d-17) 18 (block true k)
  gap : ∀ i, left o d<i → i<right o u → v i=false

namespace Meter
variable {v w : Row} {o : Int} {u d : Nat} {k x y : Bool}

theorem edge (h : Meter v o u d k) :
    left o d<o ∧ o<right o u ∧ right o d≤right o u := by
  have z := h.ordered
  simp [left,right,flight,base]
  omega

theorem not_changed (h : Meter v o u d k) (f : ∀ i<right o u, w i=v i) :
    Meter w o u d k := by
  have a := h.edge
  refine ⟨h.ordered,?_,fun i b t => (f _ t).trans (h.gap i b t)⟩
  intro i hi
  rw [f _ (by omega),h.packet i hi]

theorem send (h : Meter v o u d k) : Flight v (left o d-17) true d k := by
  refine ⟨h.packet,?_⟩
  intro i l b
  have p := h.edge.2.2
  apply h.gap
  · omega
  unfold left at b
  unfold right at p ⊢
  omega

theorem leading (h : Meter v o u d k) : v (left o d)=true := by
  simpa using h.send.head

theorem signal (h : Meter v o u d k) (t : v (right o u)=nor x y) :
    v (left o d-17+17+2*↑(flight true d))=equal u d x y := by
  rw [test,show left o d-17+17+2*↑(flight true d)=right o d by unfold left right;omega]
  by_cases e : u=d
  · simpa [e] using t
  rw [if_neg e]
  apply h.gap
  · have a := duration true d
    unfold left right
    omega
  have a := h.ordered
  unfold right flight
  omega

theorem decision (h : Meter v o u d k) (t : v (right o u)=nor x y) :
    Gate (run v (flight true d)) (o-17) k (equal u d x y) := by
  have g := h.send.arrive (h.signal t)
  rwa [show left o d-17+↑(flight true d)=o-17 by unfold left;omega] at g

theorem detect (h : Meter v o u d k) (t : v (right o u)=nor x y) :
    let a := flight true d
    (∀ m<a-1, ∀ i, o-1≤i → i≤o+1 → run v m i=false) ∧
    run v (a-1) (o-1)=true ∧ run v (a-1) o=false ∧
    run v (a-1) (o+1)=equal u d x y := by
  have g := h.send.first (h.signal t)
  dsimp only at g
  rwa [show left o d-17+17+↑(flight true d)=o by unfold left;omega] at g

end Meter
end Rule30.HeadCascade
