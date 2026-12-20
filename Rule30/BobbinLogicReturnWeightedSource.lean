import Rule30.BobbinLogicReturnWeightedRun

/-! Three independent sections of one raw binary tape. Successful
folds can supply the central population of a second comparison
directly, without a reset or any intervention. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Weighted
open HiddenTile.Ivy.Fifo (Word line)
open Tail.Mirror (order)
open Reel (ticks)
set_option Elab.async false

def front (x : Word) (u : Tape) := (westTape x (head u)).flatMap Gate.slot
def bank (n : Nat) := (ticks 0 n).flatMap Gate.slot
def rear (y : Data) (v : Tape) (q : Digit) := Energy.literal 2 (eastTape y (last q v))
def raw (x : Word) (y : Data) (u : Tape) (n : Nat) (v : Tape) (q : Digit) :=
  front x u ++ bank n ++ rear y v q

variable {x : Word} {y : Data} (u : Tape) (n : Nat) (v : Tape) (q : Digit)

theorem install (x : Word) (y : Data) : scan 0 (raw x y u n v q)=enter x y u n v q := by
  have e : raw x y u n v q=Energy.literal 2 (enter x y u n v q).ones := by
    simp only [raw,front,bank,rear,Energy.literal,enter,start,state,mid,
      List.flatMap_append,List.append_assoc]
  rw [e,Energy.install]
  rfl

theorem released (h : x=keys y) :
    let w := raw x y u n v q
    read w (stamp w (delay x (keys y)+1))=⟨q,mid u 0 (n+cost y) v⟩ := by
  dsimp only
  rw [Fifo.exact,install,deliver h]

theorem locked (h : x≠keys y) : ¬drains (enter x y u n v q) := by
  rw [Depth.drop _ (delay x (keys y))]
  have e := execute x y (head u) n (last q v)
  cases a : order x (keys y) with
  | eq => exact False.elim (h ((Tail.Mirror.sameOrder _ _).mp a))
  | lt =>
    rw [a] at e
    exact Locked.live e (.inl rfl)
  | gt =>
    rw [a] at e
    exact Locked.live e (.inr rfl)

theorem gate (x : Word) (y : Data) :
    (∃t,line source (raw x y u n v q) t=[]) ↔
      x=keys y ∧ drains ⟨q,mid u 0 (n+cost y) v⟩ := by
  rw [Fifo.halt,install]
  by_cases h : x=keys y
  · rw [Depth.drop _ (delay x (keys y)+1),deliver h];simp [h]
  exact iff_of_false (locked u n v q h) (fun g => h g.1)

/-- Subsequent computation is arbitrary and agrees with a fresh
binary input carrying the computed value at its chosen position. -/
theorem follows (h : x=keys y) :
    let w := raw x y u n v q
    let z := Energy.literal q (mid u 0 (n+cost y) v)
    Compare.together w z (stamp w ((delay x (keys y)+1)+1)) (stamp z 1) := by
  dsimp only
  apply Compare.meet (j:=0)
  rw [Fifo.exact,install,deliver h,Fifo.exact,Energy.install]
  rfl

theorem again (x' : Word) (y' : Data) (h : x=keys y) :
    turns (enter x y (westTape x' (head u)) n (eastTape y' (last q v)) 2)
      (delay x (keys y)+1)=enter x' y' u (n+cost y) v q := by
  rw [deliver h];rfl

theorem twice (x' : Word) (y' : Data) (h : x=keys y) (g : x'=keys y') :
    let w := raw x y (westTape x' (head u)) n (eastTape y' (last q v)) 2
    read w (stamp w ((delay x (keys y)+1)+(delay x' (keys y')+1)))=
      ⟨q,mid u 0 (n+cost y+cost y') v⟩ := by
  dsimp only
  rw [Fifo.exact,install,turns.add,again u n v q x' y' h,deliver g]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Weighted
