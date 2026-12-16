import Rule30.Quad.GliderCompiler
import Rule30.WatchHeadCanalFerryPad
import Rule30.ForwardLoomBobbinExact

namespace Rule30.ForwardLoom.Bobbin.Dispatch
open Rule30.HiddenTile.Ivy.Fifo (Word line)
open Quad.Glider.Courier
open Cable
open Ruler (frame)
open Rotor.Front.Pair.Compass.Queue

/-! The two rays presented by a Courier after 31 ticks are 0,q.
The final western cell of the Ferry entrance requires exactly 0.
The rest of the receive row is prepared using the false marker for
both commands. No earlier accumulator value enters this inverse. -/

def face0 (j : Int) : Row := fun i => (mark false).testBit (i-j).toNat
def surface (T : Nat) (j : Int) : Row := fun i =>
  Ferry.pad T 0 0 (i-j-1+Ferry.port T 0 0)
def endRow (T : Nat) (j : Int) : Row := rewind (face0 j) (surface T j) j 31

theorem idle (T : Nat) (j : Int) : Quad.Glider.Courier.Port (endRow T j) j false := by
  intro i l
  rw [endRow,rewind_high _ _ _ _ _ (by omega),face0,show (j+↑i-j).toNat=i by omega]

theorem lastZero (T : Nat) : Ferry.pad T 0 0 (Ferry.port T 0 0-1)=false := by
  rw [Ferry.ready _ _ _ _ (by omega) (by omega),Ferry.medium,
    show Ferry.port T 0 0-1-Ferry.port T 0 0= -1 by omega]
  rfl

theorem land {T : Nat} {j : Int} {x : Row} {q : Bool}
    (p : Quad.Glider.Courier.Port x j q) (h : Below x (endRow T j) j) :
    Below (frame x 31) (surface T j) (j+1) ∧ frame x 31 (j+1)=q := by
  have k := p.same (idle T j) h 31 (by decide)
  have r : Below (frame x 31) (surface T j) j :=
    fun i l => (k _ l).trans (rewind_low (face0 j) (surface T j) j 31 _ l)
  refine ⟨r.next ?_,p.land.2.2.1⟩
  rw [p.land.2.1,surface,show j-j-1+Ferry.port T 0 0=Ferry.port T 0 0-1 by omega,lastZero]

end Rule30.ForwardLoom.Bobbin.Dispatch
