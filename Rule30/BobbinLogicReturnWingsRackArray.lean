import Rule30.BobbinLogicReturnWingsRackPort

/-! A uniform clock grows every register. The updated head chooses
the successor of every gap, and every other updated count arrives
between those successors. The number of sweeps is independent of
the counter values and of the number of registers. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Wings.Rack
open Drift (Sends)
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

inductive Bank
  | endAt (f : Bool → State)
  | cell (g : Bool → Tape) (n : Nat) (rest : Bank)

def lay (k : Nat) (front : Bool) : Bank → Tape
  | .endAt f => stop k front f
  | .cell g n t => gap k front g ++ right n ++ lay k false t

def goal (k : Nat) (b : Bool) : Bank → State
  | .endAt f => f b
  | .cell g n t => pre (g b ++ Reel.ticks 2 (update k n b)) (goal k b t)

def stages (k : Nat) := 6*(k+1)+25
def board (k m : Nat) (a : Bank) : State := ⟨1,left m ++ lay k true a⟩
def input (k m : Nat) (a : Bank) : Word := Energy.literal 1 (board k m a).ones

theorem prepare (k : Nat) (front b : Bool) (a : Bank) :
    Sends (port k front b) (lay k front a)
      (boundary k b (goal k b a).write) (goal k b a).ones := by
  induction a generalizing front with
  | endAt f => exact stopWorks k front b f
  | cell g n t ih => exact ((gapWorks k front b g).join (store k n b)).join (ih false)

theorem size (k : Nat) (b : Bool) : (start k b).length=stages k := by
  rw [start,field,home,List.length_append,List.length_append,(duration (k+1)).1,
    show (question b ++ drain b).length=24 by cases b <;> rfl,stages]
  rfl

variable {k m : Nat} {b : Bool}

theorem realize {s : State} {w : Tape} (h : Hits k m b)
    (g : Sends (port k true b) w (boundary k b s.write) s.ones) :
    turns ⟨1,left m ++ w⟩ (stages k)=s := by
  have a := (head h).join g
  have z := Scale.closes (i:=start k b) (p:=1) (q:=s.write)
    (a:=left m ++ w) (by rw [a.1,rotate])
  rw [size,a.2] at z
  exact z

theorem run (h : Hits k m b) (a : Bank) :
    turns (board k m a) (stages k)=goal k b a :=
  realize h (prepare k true b a)

theorem binary (h : Hits k m b) (a : Bank) :
    let w := input k m a
    read w (stamp w (stages k))=goal k b a := by
  dsimp only
  rw [Fifo.exact,input,Energy.install]
  exact run h a

theorem halt (h : Hits k m b) (a : Bank) :
    (∃t,line source (input k m a) t=[]) ↔ drains (goal k b a) := by
  rw [Fifo.halt,Depth.drop _ (stages k),←Fifo.exact,binary h]

theorem available (k : Nat) (b : Bool) : ∃m,Hits k m b := by
  refine ⟨2*(k+1)+low b,?_⟩
  unfold Hits count
  cases b <;> simp [low] <;> omega

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Wings.Rack
