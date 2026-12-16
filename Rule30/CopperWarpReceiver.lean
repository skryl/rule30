import Rule30.CopperWarpRig

/-! Start the Switch pass after the requested delay. The same stationary site is already running from tick zero. -/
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

namespace Rig
variable (r : Rig)

theorem clear (t : Nat) (h : t<r.span) :
    ForwardLoom.Toggle.Clear (run r.lower t) (r.span-t) := by
  by_cases a : t<r.delay
  · have p := (finish (w:=r.u) (n:=coast r.u.length) r.packet).1
    rw [←r.land,←run_add,
      show r.delay+78*r.u.length=t+(r.delay+78*r.u.length-t) by omega,run_add] at p
    intro i hi
    have := r.room
    rw [Queue.Flare.Back.past p i (by dsimp [atSite,site,coast];omega),plain]
    apply same
    dsimp [span,duration,coast,atSite,site]
    omega
  unfold span at *
  rw [show t=r.delay+(t-r.delay) by omega,run_add,r.land,
    show r.delay+duration r.u.length-(r.delay+(t-r.delay))=duration r.u.length-(t-r.delay) by omega]
  exact before r.packet _ (by omega)

theorem ready :
    Packet (run r.lower r.span) 0 (r.u.foldl act .first) := by
  rw [span,run_add,r.land]
  exact ForwardLoom.Switch.ready r.packet

theorem answer :
    (r.u.foldl act .first=.first → Weft.onset r.start (r.span+15)) ∧
    (r.u.foldl act .first≠.first → ¬Weft.detects r.start) :=
  Weft.answer r.clear r.ready

theorem reset : run r.start r.delay=planted r.u r.source := by
  rw [start,ForwardLoom.Toggle.countdown (by unfold span;omega)
    (fun s g => r.clear s (by unfold span;omega)),r.land,span,Nat.add_sub_cancel_left]
  rfl

end Rig

end Rule30.Copper.Warp
