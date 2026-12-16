import Rule30.QueueDialSealEdit
import Rule30.CopperLoomCost

/-! For every X/Y stream beginning in XY, a generated second high controls a five-bit append after a complete sweep. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Depth
open Pulse (Word)
open Fast (Clock raw shape)
open Ruler (frame)
open Flare (bit Base same)
open Flare.Focus.Path (state live plus successor)
open Binary (age parse Move elapsed)
open Flare.Mill (trace double splice)
open Flare.Mill.Socket (Hit Quiet)
set_option maxRecDepth 4096

open ForwardLoom.Bobbin (X Y source)
open ForwardLoom.Bobbin.Fifo (letters children)
open ForwardLoom.Bobbin.Fifo.Depth (tree)
open Copper.Loom (joined)
open Seal (Layout)
open Flare.Mill.Socket (deadline)
local notation "bob" => ForwardLoom.Bobbin.source
local notation "steps" => HiddenTile.Ivy.Fifo.line bob
local notation "loadXY" => ForwardLoom.Bobbin.Fifo.load
set_option maxHeartbeats 500000


def count (u : Word) := (loadXY u).length
def opening (u : Word) := count u+6

theorem span (u : Word) : count u=5*u.length+1 :=
  ForwardLoom.Bobbin.Fifo.load.length u

theorem leading (t : Nat) : ∃v,tree t=true::v := by
  induction t with
  | zero => exact ⟨_,rfl⟩
  | succ t ih =>
    obtain ⟨v,e⟩ := ih
    rw [ForwardLoom.Bobbin.Fifo.Depth.tree,e]
    exact ⟨_,rfl⟩

theorem leadingPair (i j : Nat) : ∃v,joined i j=false::true::v := by
  obtain ⟨v,e⟩ := leading (2*i)
  rw [Copper.Loom.joined,ForwardLoom.Bobbin.Fifo.Depth.bitPrefix,e]
  exact ⟨_,rfl⟩

theorem renewed (u : Word) : steps (loadXY u) (count u)=children (letters u) := by
  have e := ForwardLoom.Bobbin.Fifo.produced (loadXY u) 0
  change steps (loadXY u) (0+count u)=children (ForwardLoom.Bobbin.Fifo.scan 0 (loadXY u)).ones at e
  rw [Nat.zero_add,ForwardLoom.Bobbin.Fifo.input] at e
  exact e

def rest (v : Word) := [false,false,false]++children (letters v)++[false]

theorem before (v : Word) :
    let u := false::true::v
    steps (loadXY u) (opening u)=true::rest v := by
  let u := false::true::v
  let q := [false,false,true,false,false,false]
  let y := true::([false,false,false]++children (letters v))
  have e : steps (loadXY u) (count u)=q++y := by rw [renewed];rfl
  have g : ForwardLoom.Bobbin.Fifo.phase (count u)=1 := by
    apply Fin.ext
    change count u%5=1
    rw [span];omega
  have d := ForwardLoom.Bobbin.Fifo.sweep e
  rw [g] at d
  exact d

theorem following (v : Word) :
    let u := false::true::v
    steps (loadXY u) (opening u+1)=rest v++X := by
  dsimp only
  have a := before v
  dsimp only at a
  rw [HiddenTile.Ivy.Fifo.tick,a]
  have p (u : Word) : HiddenTile.Ivy.Fifo.table bob (opening u)=X := by
    rw [opening,span,show 5*u.length+1+6=5*(u.length+1)+2 by omega,
      ForwardLoom.Bobbin.rules _ _ (by decide)]
    rfl
  rw [p]
  rfl

theorem active (v : Word) :
    let u := false::true::v
    live bob (loadXY u) (opening u+1) := by
  intro u k l h
  have z := ForwardLoom.Bobbin.blank (loadXY u) k (opening u-k) h
  have y : steps (loadXY u) (opening u)=true::rest v := before v
  rw [Nat.add_sub_of_le (by omega),y] at z
  contradiction

theorem widths (v : Word) :
    let u := false::true::v
    opening u+(true::rest v).length=2*count u ∧
    opening u+1+(rest v++X).length=2*count u+5 := by
  have e : (rest v).length=3+5*v.length+1 := by
    rw [rest,List.length_append,List.length_append,ForwardLoom.Bobbin.Fifo.lettersLength];rfl
  dsimp only
  rw [opening,span,List.length_append,List.length_cons,List.length_cons,List.length_cons,e,
    show X.length=5 from rfl]
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Depth
