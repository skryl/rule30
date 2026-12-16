import Rule30.CopperWarpEdit

/-! Local growth, test the generated broadcast request, then execute the two-entry decision table. The pre-table bit is physically readable before the decision. -/
namespace Rule30.Copper.Warp
open ForwardLoom.Switch
open Rule30.Copper.Weft (board padded tick place date count scriptSize)
open ForwardLoom.Toggle (atSite)
open Rotor.Front.Pair.Compass.Queue.Flare (site bit same)
open Rule30.Copper.Weft (Script)
open Rule30.Copper.Skein (pin)
open Rotor.Front.Pair.Compass hiding base ray
open Queue.Fast (Clock raw shape)
open Queue.Flare (Base inspect interior)
open Queue.Binary (age parse elapsed)
open Queue.Flare.Focus.Path (live)
open Ruler (frame)
open HiddenTile.Ivy.Fifo (Word)
open ForwardLoom.Toggle (join ray plain)
open Queue.Dial
set_option Elab.async false
open DoubleRelay.Bobbin
open Weave.Counter (Program Cell controller width chosen pack order stopping jump Fits)
set_option maxRecDepth 4096
variable {Q : Type}

namespace Link
variable (l : Link)

def test (j : Nat) := l.d+78*(4*j)
def address (j : Nat) := l.pos+39*↑(4*(l.cmd.length-j):Nat)

theorem wire (u v : Script) (e : l.cmd=u++v) {g : Bool} (h : u.foldl applyTo .first=pin g) :
    run l.row (l.test u.length) (l.address u.length)=g := by
  have b := l.loaded
  have y : l.ops=build u++(build v++l.rest) := by
    rw [ops,e,build,List.flatMap_append,List.append_assoc];rfl
  rw [y] at b
  have a := (current (build u) (build v++l.rest) b).1
  rw [effect,h,←y] at a
  rw [row,test,run_add,show l.d=l.rig.delay from rfl,l.rig.reset,
    show l.rig.u=l.ops from rfl,←length]
  have z : l.address u.length = atSite (front (coast l.ops.length) (build v++l.rest))+4 := by
    unfold address pos Skein.tip atSite site front
    rw [e,List.length_append,List.length_append,length]
    omega
  rw [z,a]
  cases g <;> rfl

end Link

variable {α : Type} (c : Track.Controller α)
def request : Damask.Kit α where
  flag _ := false
  request x _ := (c.output false x).any c.flag
  n := 0
  bit _ _ _ _ := false

def localPass (w : List α) := Damask.head (request c) w
def convert (f : Bool → Bool) : Command := fun s => pin (f (decide (s=.first)))
def script (f : Bool → Bool) (w : List α) := localPass c w ++ [convert f]

theorem collected (w : List α) :
    Damask.choice (request c) false w=(w.flatMap (c.output false)).any c.flag := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [Damask.choice,List.flatMap_cons,List.any_append,←ih];rfl

theorem gathered (w : List α) (h : Track.kind c w=.localStep) :
    (localPass c w).foldl applyTo .first=pin ((Track.step c w).any c.flag) := by
  rw [localPass,Damask.result,collected,Track.step,h]

theorem emitted (f : Bool → Bool) (w : List α) (h : Track.kind c w=.localStep) :
    (script c f w).foldl applyTo .first=pin (f ((Track.step c w).any c.flag)) := by
  rw [script,List.foldl_append,gathered _ _ h]
  cases (Track.step c w).any c.flag <;> rfl

theorem size (f : Bool → Bool) (w : List α) : (script c f w).length=4*w.length+3 := by
  rw [script,List.length_append,localPass,Damask.headSize,List.length_singleton]

end Rule30.Copper.Warp
