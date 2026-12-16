import Rule30.BobbinWeftBoot

/-! The queue is read on the alarm orbit itself. At every actual
launch, including both ends, only the right command and the entire
tape parse. Every transition has one allowed clock increment. -/
namespace Rule30.ForwardLoom.Bobbin.Weft
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Copper.GuardDuet (Board)
open Queue.Binary (age)
set_option Elab.async false
set_option maxRecDepth 12000

variable (p : Task) (x y : Word)

def clock := (rig p x y.length).clock (seed p x y)
def window (i : Nat) (z : Row) : Row := fun j => z ((rig p x y.length).point (date p x y i) j)
def view (i : Nat) := window p x y i (now p x y i)
def parsed (i : Nat) (z : Row) (j : Nat) (v : Word) :=
  Queue.Binary.parse (clock p x y) (Queue.Fast.raw source).length (window p x y i z) j v=true
def seen (i : Nat) (v : Word) := parsed p x y i (now p x y i) i v
def actual := Queue.Flare.Focus.Path.state source (seed p x y)

variable {i : Nat}

theorem moving (u : active p x y i) :
    view p x y i=(clock p x y).row ((rig p x y.length).stamp (seed p x y) i) := by
  rw [view,started _ _ _ u]
  funext j
  exact (rig p x y.length).moving _ _ _

theorem canonical (u : active p x y i) :
    view p x y i=(rig p x y.length).baseClock.row
      (age i (line source (seed p x y) i)) := by
  rw [moving _ _ _ u,clock,Board.row_eq]
  exact congrArg _ (Queue.Binary.reaches ((rig p x y.length).initialAge (seed p x y)) u).2.1

theorem unique (u : active p x y i) (j : Nat) (v : Word) :
    parsed p x y i (now p x y i) j v ↔ i=j ∧ v=line source (seed p x y) i := by
  unfold parsed
  rw [←view,moving _ _ _ u]
  obtain ⟨_,a,b⟩ := Queue.Binary.reaches ((rig p x y.length).initialAge (seed p x y)) u
  exact Queue.Binary.parsed _ a b _ _

theorem read (u : active p x y i) {v : Word} (e : line source (seed p x y) i=v) :
    seen p x y i v := (unique _ _ _ u _ _).mpr ⟨rfl,e.symm⟩

theorem initial (j : Nat) (v : Word) :
    parsed p x y 0 (row p x y) j v ↔ 0=j ∧ v=seed p x y := by
  rw [←starts,unique _ _ _ (through _ _ _ (Nat.zero_le _))]
  rfl

theorem advance (u : active p x y (i+1)) :
    ∃ t, 0<t ∧ (∀ d,Queue.Binary.Move (clock p x y) (Queue.Fast.shape source)
      (view p x y i) d ↔ d=t) ∧
      time p x y (i+1)=time p x y i+(rig p x y.length).rate*t ∧
      view p x y (i+1)=Ruler.frame (view p x y i) ((rig p x y.length).rate*t) := by
  have l : active p x y i := fun j h => u _ (Nat.lt_succ_of_lt h)
  rw [moving _ _ _ l,moving _ _ _ u]
  let b := rig p x y.length
  obtain ⟨_,_,t,k,m,a,_⟩ := Queue.Binary.move (b.table (seed p x y)) (b.initialAge _) u
  change b.stamp (seed p x y) i+t=b.stamp _ (i+1) at a
  refine ⟨t,k,m,?_,?_⟩
  · have z : date p x y 0≤date p x y i := by
      cases i with
      | zero => exact Nat.le_refl _
      | succ i => exact Nat.le_of_lt (b.orderedAt l (show 0<i+1 by omega))
    have e : date p x y (i+1)=date p x y i+b.rate*t := by
      unfold date Board.commandAt
      rw [←a,←Nat.add_assoc,Nat.mul_add]
    rw [time,time,e]
    change _=date p x y i-date p x y 0+b.rate*t
    omega
  rw [←a,Queue.Fast.Clock.add]
  rfl

end Rule30.ForwardLoom.Bobbin.Weft
