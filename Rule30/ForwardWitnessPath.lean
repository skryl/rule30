import Rule30.ForwardWitnessTrace

/-!
The physical clock path realizes the same long and short legs
as a read. Its only tests during those legs are a pilot origin,
a local meeting and the witness's physical origin.
-/
namespace Rule30.ForwardWitness
open Rotor.Front.Pair.Compass
open Queue (budget)
open ForwardBounce (Desk)
open ForwardRhythm (Hit Read changed width)
open ForwardLocal (Locate)
open ForwardDelay (view)

variable {d n h k : Nat} {x : Desk} {e : Hit} {u v : Row} {l : Bool}

theorem seek (g : Locate h u k v l) : v=view u (k-h) (-2*↑(k-h)) := by
  induction g with
  | left | right => simp [ForwardDelay.zero,Ruler.origin]
  | @go h x j y l _ _ g ih =>
    have q := g.count
    rw [ih,ForwardDelay.move,show 1+(j-(h+1))=j-h by omega,
      show (-2:Int)+ -2*↑(j-(h+1))= -2*↑(j-h) by omega]

theorem walkEnd (g : Read d x (width d n) e) :
    bits x e (walk x e)=ForwardBeat.raw e.port.pose 0 := by
  rw [bits,if_pos (Nat.le_refl _)]
  simp only [ForwardBeat.raw,walk,seek g.1.2]

theorem handoff (g : Read d x (width d n) e) (m : Mode) :
    let s := hold m (walk x e)
    let w := width d n
    let t := budget d e.long
    let r := budget d e.short
    First (longStop s w) t ∧ longA s w t=a (turn m) e.clock ∧
      longB s w t=b (turn m) e.clock ∧
      (if changed d e.port e.long then r=0 ∧ after d m e=turn m
       else First (fun u => site (shortB e.clock u)=0) r ∧
         shortA (turn m) e.clock r=a (after d m e) e.clock ∧
         shortB e.clock r=b (after d m e) e.clock) := by
  obtain ⟨i,j,k⟩ := timings g
  have l := longFinal d n (hold m (walk x e))
  rw [turn_hold] at l
  dsimp only
  rw [j,i,k,i]
  refine ⟨l.1,l.2.1,l.2.2,?_⟩
  rw [after,i]
  split
  · simp [budget]
  exact shortFinal d n (turn m)

end Rule30.ForwardWitness
