import Rule30.BobbinHingeBoot

/-! The queue is read on the alarm orbit itself. At every actual
launch, including both ends, only the right command and the entire
tape parse. Every transition has one allowed clock increment. -/
namespace Rule30.ForwardLoom.Bobbin.Hinge
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Copper.GuardDuet (Board)
open Queue.Binary (age)
set_option Elab.async false
set_option maxRecDepth 12000

variable (p : Test) (x : Word)

def clock := (rig p x).clock (p.input x)
def window (i : Nat) (z : Row) : Row := fun j => z ((rig p x).point (date p x i) j)
def view (i : Nat) := window p x i (now p x i)
def parsed (i : Nat) (z : Row) (j : Nat) (v : Word) :=
  Queue.Binary.parse (clock p x) (Queue.Fast.raw source).length (window p x i z) j v=true
def seen (i : Nat) (v : Word) := parsed p x i (now p x i) i v
def actual := Queue.Flare.Focus.Path.state source (p.input x)

variable {i : Nat}

theorem moving (u : active p x i) :
    view p x i=(clock p x).row ((rig p x).stamp (p.input x) i) := by
  rw [view,started _ _ u]
  funext j
  exact (rig p x).moving _ _ _

theorem canonical (u : active p x i) :
    view p x i=(rig p x).baseClock.row
      (age i (line source (p.input x) i)) := by
  rw [moving _ _ u,clock,Board.row_eq]
  exact congrArg _ (Queue.Binary.reaches ((rig p x).initialAge (p.input x)) u).2.1

theorem unique (u : active p x i) (j : Nat) (v : Word) :
    parsed p x i (now p x i) j v ↔ i=j ∧ v=line source (p.input x) i := by
  unfold parsed
  rw [←view,moving _ _ u]
  obtain ⟨_,a,b⟩ := Queue.Binary.reaches ((rig p x).initialAge (p.input x)) u
  exact Queue.Binary.parsed _ a b _ _

theorem read (u : active p x i) {v : Word} (e : line source (p.input x) i=v) :
    seen p x i v := (unique _ _ u _ _).mpr ⟨rfl,e.symm⟩

theorem initial (j : Nat) (v : Word) :
    parsed p x 0 (row p x) j v ↔ 0=j ∧ v=p.input x := by
  rw [←starts,unique _ _ (before _ _ (Nat.zero_le _))]
  rfl

theorem advance (u : active p x (i+1)) :
    ∃ t, 0<t ∧ (∀ d,Queue.Binary.Move (clock p x) (Queue.Fast.shape source)
      (view p x i) d ↔ d=t) ∧
      time p x (i+1)=time p x i+(rig p x).rate*t ∧
      view p x (i+1)=Ruler.frame (view p x i) ((rig p x).rate*t) := by
  have l : active p x i := fun j h => u _ (Nat.lt_succ_of_lt h)
  rw [moving _ _ l,moving _ _ u]
  let b := rig p x
  obtain ⟨_,_,t,k,m,a,_⟩ := Queue.Binary.move (b.table (p.input x)) (b.initialAge _) u
  change b.stamp (p.input x) i+t=b.stamp _ (i+1) at a
  refine ⟨t,k,m,?_,?_⟩
  · have z : date p x 0≤date p x i := by
      cases i with
      | zero => exact Nat.le_refl _
      | succ i => exact Nat.le_of_lt (b.orderedAt l (show 0<i+1 by omega))
    have e : date p x (i+1)=date p x i+b.rate*t := by
      unfold date Board.commandAt
      rw [←a,←Nat.add_assoc,Nat.mul_add]
    rw [time,time,e]
    change _=date p x i-date p x 0+b.rate*t
    omega
  rw [←a,Queue.Fast.Clock.add]
  rfl

end Rule30.ForwardLoom.Bobbin.Hinge
