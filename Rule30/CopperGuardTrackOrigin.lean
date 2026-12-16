import Rule30.CopperGuardTrackDeadline

/-!
Begin the physical run at the actual first command. This includes
all input letters in the moving representation at tick zero,
even those which the selected lane will eventually discard.
The shift of time changes the left wall phase but not the
location of the fixed 01 alarm. Restore the common period at
most thirteen 41-cell links to its west.
-/
namespace Rule30.Copper.GuardTrack
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Weave (Machine start input letter cost stream middle slot)
open Track (machine)
open Queue.Flare.Focus.Path (live)
set_option maxRecDepth 8192

open GuardDuet (Board)
open Watched.Control.Motion.Duet (Map State second compute)
open Watched.Control.Motion.Duet renaming first → primary

open Queue.Tower.Sentry.Canal (Lower wall wall_read)
open GuardCompact (links cost)

structure Origin where
  board : Board
  tape : Word
  ready : board.commandAt tape 0≤board.trigger

variable (o : Origin)

def zero := o.board.commandAt o.tape 0
def initialRow := run o.board.row (zero o)
def phase := 4+links o.board.trigger-cost (o.board.trigger-zero o)
def spare := 13-phase o%13
def floor : Int := -41*↑(spare o)
def east : Int := o.board.lodge.roof-o.board.shift+↑(zero o)
def patchSize := (east o-floor o-1).toNat

theorem active : Lower (initialRow o) 0 (phase o) := by
  intro i
  have g := GuardCompact.west o.board.response.1.1 (zero o) o.ready
    (o.board.shift-↑i) (by change _≤o.board.shift;omega)
  rw [show GuardCompact.site o.board.station o.board.trigger=o.board.shift by rfl,
    show (o.board.shift-(o.board.shift-↑i)).toNat=i by omega] at g
  rw [initialRow,o.board.placed,translate,show o.board.shift+(0-↑i)=o.board.shift-↑i by omega]
  exact g

theorem left : Lower (initialRow o) (floor o) 0 := by
  have e := (Coupler.downstream (active o) (spare o)).phase (u:=0) (by unfold spare;omega)
  rw [show (0:Int)-41*↑(spare o)=floor o by unfold floor;omega] at e
  exact e

theorem right (i : Int) (u : east o≤i) : initialRow o i=false := by
  have q : run (fun _ => false) (zero o) i=false := by
    suffices f : ∀ n j,run (fun _ => false) n j=false from f _ _
    intro n
    induction n with
    | zero => intro;rfl
    | succ n ih => intro j;rw [run,step,ih,ih,ih];rfl
  rw [initialRow,←q]
  apply light_cone
  intro j a _
  rw [o.board.placed,Copper.place]
  exact o.board.lodge.clear [] _ (by unfold east at u;omega)

def load (f : Word → Origin) : Encoding where
  left := wall
  right := ⟨[false],by decide⟩
  start w := floor (f w)+1
  data w := List.ofFn fun i : Fin (patchSize (f w)) => initialRow (f w) (floor (f w)+1+↑i.val)

theorem loaded (f : Word → Origin) (w : Word) : (load f).row w=initialRow (f w) := by
  funext i
  rw [Encoding.row]
  dsimp only [load]
  by_cases h : i≤floor (f w)
  · rw [if_pos (by omega),wall_read]
    have z := left (f w) (floor (f w)+1-i-1).toNat
    rw [show floor (f w)-↑(floor (f w)+1-i-1).toNat=i by omega] at z
    exact z.symm
  rw [if_neg (by omega)]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn,
      show floor (f w)+1+↑(i-(floor (f w)+1)).toNat=i by omega]
  rename_i a
  simp only [List.length_ofFn,patchSize] at a
  rw [right _ _ (by omega)]
  simp [Period.read]

end Rule30.Copper.GuardTrack
