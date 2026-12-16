import Rule30.CopperWarpPatch

/-! A physically shared bit. It carries the logical output and lies in the low digits of every sufficiently late authentic visit, independent of the launch delay. -/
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

structure Link where
  p : CTS.Program
  w : Word
  cmd : Script
  d : Nat

namespace Link
variable (l : Link)
def rest := Weft.idle (22*(l.d+1))
def ops := build l.cmd ++ l.rest
def rig : Rig := ⟨l.p,l.w,l.ops,l.d,by
  rw [ops,List.length_append,rest,Weft.idleSize];omega⟩

def contact := l.d+78*(build l.cmd).length
def lead := 117*(build l.cmd).length+6
def pos := Skein.tip l.ops.length l.rest.length
def row := l.rig.start
def edited := Skein.altered l.row l.contact l.pos

theorem loaded : Packet l.rig.source (base l.ops) .first := l.rig.packet

theorem offset : l.rig.origin=l.pos-↑l.contact+↑l.lead := by
  change atSite (base l.ops)+10-↑l.d=_
  unfold base pos contact lead front Skein.tip atSite site ops
  rw [List.length_append]
  omega

theorem after : l.contact≤l.rig.span := by
  change l.contact≤l.d+duration l.ops.length
  unfold contact duration ops
  rw [List.length_append]
  omega

theorem point : 14≤l.pos := by
  unfold pos Skein.tip atSite site rest
  rw [Weft.idleSize]
  omega

theorem reached :
    run l.row l.contact=run (planted l.ops l.rig.source) (78*(build l.cmd).length) := by
  rw [row,contact,run_add,show l.d=l.rig.delay from rfl,l.rig.reset]
  rfl

variable {g : Bool}

theorem carry (h : l.cmd.foldl applyTo .first=pin g) :
    run l.row l.contact l.pos=g := by
  rw [l.reached]
  have p := (current (build l.cmd) l.rest l.loaded).1
  rw [effect,h] at p
  cases g <;> exact p

theorem detect (h : l.cmd.foldl applyTo .first=pin g) :
    (g=true → Weft.onset l.row (l.rig.span+15)) ∧
    (g=false → ¬Weft.detects l.row) := by
  have a : l.rig.u.foldl act .first=pin g := by
    change l.ops.foldl act .first=_
    rw [ops,List.foldl_append,rest,Weft.neutral,effect,h]
  have z := l.rig.answer
  rw [a] at z
  constructor
  · intro e;rw [e] at z;exact z.1 rfl
  intro e;rw [e] at z;exact z.2 (by decide)

def frameEdit (k : Nat) : Row := fun i => l.edited (l.rig.visit k) (i+↑(l.rig.visit k))

theorem veto (k : Nat) (h : live l.p l.w k) (a : l.contact≤l.rig.visit k) (b : l.lead≤k)
    (m : Nat) (v : Word) : ¬parse l.rig.runner m (l.frameEdit k) k v=true := by
  have d : l.frameEdit k=l.rig.sample l.contact l.pos k := by
    funext i
    rw [frameEdit,edited,Skein.altered,if_neg (by omega)]
    rfl
  rw [d]
  exact l.rig.displaced _ _ _ h a (by rw [l.offset];omega) (by rw [l.offset];omega) m v

end Link

end Rule30.Copper.Warp
