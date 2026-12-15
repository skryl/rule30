import Rule30.CompassBellApertureSevenSoundRelayTap
import Rule30.CompassBellApertureSevenSoundPowerNeighbor

/-! One physical tick before the Queue move finishes, one
specified neighbor has exactly the same effect as editing the
generated tap. The two resulting entire rows are equal. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.RelayGate.Fold
open SparseTag (Bits)
open Rotor.Front.Pair.Compass.Queue
open Tower.Sentry renaming flip → flipCell
open Population (nudge neighbor)

private theorem follow (x : Row) (p : Int) (h : x p=true) (a : Rule30.step x (p-1)=false) :
    Rule30.step (flipCell x (p-1))=flipCell (Rule30.step x) p := by
  have q : nudge x p=flipCell x (p-1) := by rw [nudge,neighbor,if_pos h]
  have y := Population.west x p a
  have z := Population.invert x p
  rw [q] at y z
  funext i
  rcases Int.lt_trichotomy i p with u|rfl|u
  · rw [y _ u,flipCell,Tower.trial,if_neg (by omega)]
  · rw [z,flipCell,Tower.trial,if_pos rfl]
  have q' : flipCell (Rule30.step x) p i = Rule30.step x i := by
    rw [flipCell,Tower.trial,if_neg (by omega)]
  rw [q']
  simp only [Rule30.step,flipCell,Tower.trial]
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]

variable (v : Bits) (b c : Bool)

private theorem previous : run (cells v b c) 195 (contactAt v.length)=true := by
  have g := (Mark.above (script v c) b).run 195 1
  rw [Ruler.frame,Mark.ray,size,(geometry _).1,show contactAt v.length-196+↑(1:Nat)+↑(195:Nat)=
    contactAt v.length by omega] at g
  exact g.trans (by cases b <;> decide +kernel)

private theorem below : run (cells v b c) 196 (contactAt v.length-1)=false := by
  have e : pin 196 (script v c).length=contactAt v.length := by rw [size,(geometry _).1]
  have g := prepared v b c (contactAt v.length-1) (by omega)
  rw [target,prep,show contactAt v.length-1-zero 196 (script v c).length=6 by
    unfold pin at e;omega,if_neg (by decide)] at g
  exact g.trans (by decide +kernel)

def early := flipCell (run (code.row (data v b c)) 195) (contactAt v.length-1)

theorem first : Rule30.step (early v b c)=cut v b c := by
  rw [early,layout,edited]
  exact follow _ _ (previous v b c) (below v b c)

theorem continued (i : Nat) : run (early v b c) (i+1)=run (cut v b c) i := by
  rw [show i+1=1+i by omega,run_add,show run (early v b c) 1=Rule30.step (early v b c) from rfl,
    first]

end Rule30.Watched.Control.Seven.Edge.Sound.RelayGate.Fold
