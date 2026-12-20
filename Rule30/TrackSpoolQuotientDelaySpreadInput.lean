import Rule30.TrackSpoolQuotientDelaySpreadQueue
import Rule30.TrackSpoolQuotientDelayQueue

/-!
The only active data choices in the aligned signal are the original
input bits, complemented once each. Slot lengths, neutral alignment,
source width and sample positions ignore those choices. Changing input
requires no external run to set up any of these quantities.
-/
namespace Rule30.TrackSpool.Quotient.Delay.Spread
open LampStop.Octave.Half
open HiddenTile HiddenFollow.Phase Arithmetic
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5500
open Order (Word)

theorem same {u v : Code} (h : u.map Prod.fst=v.map Prod.fst) :
    Pace.age u=Pace.age v ∧ Pace.top 164 u=Pace.top 164 v := by
  obtain ⟨b,f⟩ := Order.costEq h
  have c : Pace.padding u=Pace.padding v := by rw [Pace.padding,Pace.padding,Pace.base,Pace.base,b,f]
  rw [Pace.top,Pace.top,(Pace.dimensions u).2.2.1,(Pace.dimensions v).2.2.1,b,f,c,
    Pace.age,Pace.age,Pace.base,Pace.base,(Pace.size u).1,(Pace.size u).2.2,
    (Pace.size v).1,(Pace.size v).2.2,b,f,c]
  exact ⟨rfl,rfl⟩

namespace Layout

def program (l : Layout) (p : CTS.Program) (i : Fin p.size) (w : Word) :=
  align (l.load p i 0 true w) (l.pos (Spread.width p i w.length))
def count (l : Layout) (p : CTS.Program) (i : Fin p.size) (n : Nat) :=
  68*lift (Pace.age (l.load p i 0 true (List.replicate n false))) (l.pos (Spread.width p i n))

variable (l : Layout) {p : CTS.Program} (i : Fin p.size) (w : Word)

theorem layout :
    l.program p i w=l.load p i 0 true w++List.replicate (l.count p i w.length) (0,false) := by
  have a : Pace.age (l.load p i 0 true w)=
      Pace.age (l.load p i 0 true (List.replicate w.length false)) := by
    apply (same _).1
    rw [(l.fixed _ _ _ _).1,(l.fixed _ _ _ _).1,List.length_replicate]
  rw [program,align,count,a]

theorem independent :
    (l.program p i w).map Prod.fst=l.weights p i 0 true w.length++
      List.replicate (l.count p i w.length) 0 ∧
    (l.program p i w).map Prod.snd=w.map Bool.not++
      List.replicate (l.count p i w.length) false := by
  rw [l.layout,List.map_append,List.map_append,(l.fixed _ _ _ _).1,(l.fixed _ _ _ _).2,
    List.map_replicate,List.map_replicate]
  exact ⟨rfl,rfl⟩

theorem common (v : Word) (e : w.length=v.length) :
    Pace.age (l.program p i w)=Pace.age (l.program p i v) ∧
    Pace.top 164 (l.program p i w)=Pace.top 164 (l.program p i v) := by
  apply same
  rw [(l.independent _ _).1,(l.independent _ _).1,e]

theorem physical {u v : Code} {k : Nat} {b : Bool}
    (e : l.program p i w=u++(k,!b)::v) :
    let x := l.source p i w
    let j := Pace.top 164 (l.program p i w)-↑(Pace.width u)
    let t := 1854+Pace.cost u
    frame x (t+905) (j-1210)=(!b) ∧ frame x (t+1854) (j-2472)=b ∧
      frame x (t+3247) (j-4341)=(!b) := by
  have a := Pace.Halve.data start 164 u v k (!b)
  rw [←e,Bool.not_not] at a
  exact a

end Layout
end Rule30.TrackSpool.Quotient.Delay.Spread
