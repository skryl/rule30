import Rule30.ForwardLoomSwitchBlock
import Rule30.CompassQueueFlareFocusSchedule
import Rule30.CenterEdge

/-! A switch with arbitrary upper ray. Its register, controller
and periodic western tail are unchanged. -/
namespace Rule30.ForwardLoom.Switch.Couple
open Rotor.Front.Pair.Compass.Queue.Flare
open Toggle (atSite)
open Center.Reverse (word)

def cut (w : Tape) := atSite (base w)+10
def border (w : Tape) := origin w.length-77
def input (w : Tape) (b : State) (x : Row) := fuse (cut w) (seed (base w) b) x
def stage (w : Tape) (b : State) (x : Row) := planted w (input w b x)

variable (w : Tape) (b : State) (x : Row)

theorem order : origin w.length≤atSite (base w) := by
  unfold origin atSite site
  omega

theorem ready : Packet (input w b x) (base w) b := by
  have h := packet (base w) b
  constructor
  · intro i hi
    rw [input,fuse,if_pos (by unfold cut;omega),h.1 _ hi]
  have e : word (input w b x) (atSite (base w)) 10=word (seed (base w) b) (atSite (base w)) 10 := by
    apply Center.words_equal
    intro i hi
    rw [input,fuse,if_pos (by unfold cut;omega)]
  rw [e]
  exact h.2

theorem below (i : Int) (h : i<cut w) : stage w b x i=row w b i := by
  have a : input w b x i=seed (base w) b i := if_pos h
  unfold stage row planted Toggle.join load fuse
  rw [a]

theorem higher (i : Int) (h : cut w≤i) : stage w b x i=x i := by
  have a : atSite (base w)≤i := by unfold cut at h;omega
  have p : Toggle.ray (duration w.length)<i := by unfold atSite site at a;unfold Toggle.ray;omega
  rw [stage,planted,Toggle.join,if_neg (by omega),load,fuse,
    if_neg (show ¬i<atSite (front (coast w.length) w) by unfold base at a;omega),input,fuse,if_neg (by omega)]

theorem plate : Base (stage w b x) (origin w.length) 124 := by
  intro i hi
  have a := order w
  rw [below _ _ _ _ (by unfold cut;omega),lower _ _ _ (by omega),
    if_pos (by unfold Toggle.ray;unfold origin pad at hi;omega),
    Toggle.below _ _ (by unfold origin pad at hi;omega),Toggle.plain]
  apply same
  dsimp [origin,pad,duration,coast]
  omega

theorem wall : Base (stage w b x) (border w) 47 := by
  intro i hi
  rw [plate w b x i (by unfold border at hi;omega)]
  apply same
  unfold border
  omega

theorem event : Prefix.alarm.eventually (stage w b x) ↔ w.foldl act b=.first :=
  detector (ready w b x)

theorem report :
    (w.foldl act b=.first → first (stage w b x) (5434*w.length+16)) ∧
    (w.foldl act b≠.first → ¬rings (stage w b x)) := by
  rw [show 5434*w.length+16=duration w.length+16 by dsimp [duration,coast];omega]
  exact result (ready w b x)

end Rule30.ForwardLoom.Switch.Couple
