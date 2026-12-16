import Rule30.CopperDamaskResult
import Rule30.QueueDialSealEdit

/-! An unmodified moving queue and a three-state Switch on a common row. The compiler can delay the Switch while keeping the literal binary table and tape from tick zero. -/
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

structure Rig where
  p : CTS.Program
  w : Word
  u : Tape
  delay : Nat
  room : delay<u.length

namespace Rig
variable (r : Rig)
def launch := atSite (base r.u)
def limit := r.launch+10
def origin := r.limit-↑r.delay
def bound := r.origin+↑(Seal.width r.p r.w)
def rail : Row := fun i => ((raw r.p++r.w)[(i-r.origin).toNat]?).getD false
def stage := load (coast r.u.length) r.u (seed (base r.u) .first)
def lower := stitch r.rail (fun i => r.stage (i+↑r.delay)) r.origin r.delay
def span := r.delay+duration r.u.length
def start := join r.lower r.span
def source := fuse r.launch (plate r.launch 0) (run r.lower r.delay)

theorem left (i : Int) (h : i<r.limit) : run r.lower r.delay i=r.stage i := by
  have d := Copper.lower r.rail (fun j => r.stage (j+↑r.delay)) r.origin r.delay
    (i-↑r.delay) (by unfold origin;omega)
  rw [frame,Int.sub_add_cancel] at d
  simpa only [lower,Int.sub_add_cancel] using d

theorem packet : Packet r.source (base r.u) .first := by
  have p := ForwardLoom.Switch.packet (base r.u) .first
  refine ⟨?_,?_⟩
  · intro i l;rw [source,fuse,if_pos (show i<r.launch from l)];rfl
  have h : Center.Reverse.word r.source r.launch 10=
      Center.Reverse.word (seed (base r.u) .first) r.launch 10 := by
    apply Center.words_equal
    intro i hi
    rw [source,fuse,if_neg (by omega),r.left _ (by unfold limit;omega),stage,load,fuse,
      if_neg (by unfold launch base;omega)]
  rw [launch] at h
  rw [h];exact p.2

theorem land :
    run r.lower r.delay=load (coast r.u.length) r.u r.source := by
  funext i
  by_cases l : i<r.launch
  · rw [r.left _ (by unfold limit;omega),stage,load,load,fuse,fuse,
      if_pos (show i<atSite (front (coast r.u.length) r.u) from l),
      if_pos (show i<atSite (front (coast r.u.length) r.u) from l)]
  rw [load,fuse,if_neg (show ¬i<atSite (front (coast r.u.length) r.u) from l),
    source,fuse,if_neg l]

theorem ordered : 9≤r.origin := by
  have := r.room
  unfold origin limit launch atSite site base front coast
  omega

theorem literal (i : Int) (h : r.origin≤i) : r.start i=r.rail i := by
  have := r.ordered
  rw [start,join,if_neg (by unfold ray;omega)]
  exact Copper.upper _ _ _ _ _ h

theorem blank (i : Int) (h : r.bound≤i) : r.start i=false := by
  unfold bound Seal.width at h
  rw [r.literal _ (by omega),rail,List.getElem?_eq_none (by rw [List.length_append];omega)]
  rfl
end Rig

end Rule30.Copper.Warp
