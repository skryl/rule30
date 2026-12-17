import Rule30.TrackPairReadSnapshotUniversal
import Rule30.TrackPairReadPlain

/-! The newest row carries its own clock if absolute coordinates and
the rightmost live site are available. Locating that site from a
complete finite list costs extra work outside the bounded read. -/
namespace Rule30.TrackPairRead.Snapshot
open Rotor.Front.Pair.Compass
open Pulse (Word)
open DoubleRelay.Bobbin.Track
set_option Elab.async false
set_option maxHeartbeats 1800000

def rightmost (x : Row) (r : Int) := x r=true ∧ ∀j>r,x j=false

theorem rim (p : CTS.Program) (w : Word) (t : Nat) :
    rightmost (run ((Queue.code p).row w) t) (Queue.stop p+t) := by
  refine ⟨Four.edge p w true t,?_⟩
  have h : ∀i>Queue.stop p,((Queue.code p).row w) i=false := by
    intro i e
    rw [Queue.encoded]
    exact Queue.outside p w i (.inr e)
  intro j l
  have d := (Pulse.dark h t).2 (j-↑t) (by omega)
  rwa [Ruler.frame,Int.sub_add_cancel] at d

theorem uniqueRim {x : Row} {r s : Int} (a : rightmost x r) (b : rightmost x s) : r=s := by
  rcases (show r<s ∨ r=s ∨ s<r by omega) with l|l|l
  · have d := a.2 s l
    rw [b.1] at d
    contradiction
  · exact l
  · have d := b.2 r l
    rw [a.1] at d
    contradiction

def tick (p : CTS.Program) (r : Int) : Nat := (r-Queue.stop p).toNat

def fromRow (mode : Mode) (p : CTS.Program) (cap : Nat → Nat) (x : Row) (r : Int) :=
  detect mode p (cap (tick p r)) (tick p r) x

theorem recover {p : CTS.Program} {w : Word} {t : Nat} {r : Int}
    (h : rightmost (run ((Queue.code p).row w) t) r) : tick p r=t := by
  rw [uniqueRim h (rim ..),tick]
  omega

def onRow (mode : Mode) (p : CTS.Program) (cap : Nat → Nat) (x : Row) :=
  ∃r,rightmost x r ∧ fromRow mode p cap x r=true

theorem sameRow (mode : Mode) (p : CTS.Program) (w : Word) (cap : Nat → Nat) (t : Nat) :
    onRow mode p cap (run ((Queue.code p).row w) t) ↔
      seen mode p ((Queue.code p).row w) cap t=true := by
  constructor
  · rintro ⟨r,h,d⟩
    rw [fromRow,recover h] at d
    exact d
  intro d
  refine ⟨_,rim p w t,?_⟩
  rw [fromRow,recover (rim p w t)]
  exact d

theorem fixedEdge (mode : Mode) (p : Two.CM.Table) (s : Two.CM.State) {cap : Nat → Nat}
    (g : grows cap) (cut : Nat) :
    let x := Fixed.encoding.row (Fixed.input (Two.CM.program p) (Two.CM.start p s))
    (∃t,cut<t ∧ onRow mode Fixed.source cap (run x t)) ↔ Two.CM.Terminates p s := by
  dsimp only [Fixed.encoding]
  simp only [sameRow]
  exact fixedReader mode p s g cut

theorem twinEdge (mode : Mode) (p : Two.CM.Table) (s : Two.CM.State) {cap : Nat → Nat}
    (g : grows cap) (cut : Nat) :
    let x := Twin.Fixed.row (Two.CM.program p) (Two.CM.start p s)
    (∃t,cut<t ∧ onRow mode Twin.Fixed.program cap (run x t)) ↔ Two.CM.Terminates p s := by
  dsimp only [Twin.Fixed.row]
  simp only [sameRow]
  exact twinReader mode p s g cut

end Rule30.TrackPairRead.Snapshot
