import Rule30.ForwardLoomBobbinReleaseRun
import Rule30.ForwardLoomBobbinGearRead

/-! Read the actual two commands at phase two in the original source.
Both operands occupy the same offsets for all sixteen choices of gate. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Release
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

def start (n m : Nat) := time n m+(wing n 1 m).length

theorem command (n m : Nat) (h : m≤n) :
    phase (start n m+12)=2 ∧ phase (start n m+22)=2 := by
  have a := scan.write (time n m) (wing n 1 m)
  rw [(generated n m 0 false false h).1] at a
  have e : phase (start n m)=0 := a.symm.trans (schedule n 1 m h).1
  have f : start n m%5=0 := congrArg Fin.val e
  constructor <;> apply Fin.ext <;> simp only [phase,show (2 : Digit).val=2 from rfl] <;> omega

set_option maxHeartbeats 1000000 in
theorem bits (g : Gate) (p a b : Bool) :
    (raw (card g p a b))[12]?=some a ∧ (raw (card g p a b))[22]?=some b := by
  decide +revert +kernel

theorem reads (n m : Nat) (g : Gate) (a b : Bool) (h : m≤n) :
    let w := seed n g a b
    (line source w (start n m+12)).head?=some (change m a) ∧
    (line source w (start n m+22)).head?=some (change m b) := by
  have e := (generated n m g a b h).2
  rw [page,frame,List.append_assoc] at e
  have t := sweep e
  rw [List.append_assoc] at t
  let p := change (n-m) false
  let c := raw (card g p (change m a) (change m b))
  have atSite (d : Nat) (l : d<45) :
      (line source (seed n g a b) (start n m+d)).head?=c[d]? := by
    have u : d<c.length := (width g p _ _).symm ▸ l
    exact (Gear.peek t d (by rw [List.length_append,width];omega)).trans
      (List.getElem?_append_left u)
  dsimp only
  rw [atSite 12 (by decide),atSite 22 (by decide)]
  exact bits _ _ _ _

end Rule30.ForwardLoom.Bobbin.Fifo.Release
