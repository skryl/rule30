import Rule30.TrackSpoolQuotientDelayTrailPairBoard

/-!
For a generated queue 0 b 0 d w the active pop at phase 3 writes
an optional 1. The next active phase, 0, adds another optional 1.
Use two adjacent cells of the later row as the binary length of
the unary output. Diagnostic runs have a different observation,
combining the parity and the nonempty flag at two fixed dates.
-/
namespace Rule30.TrackSpool.Quotient.Delay.Trail
open Order (Word)
open HiddenTile HiddenTile.Relay
open Arithmetic (Unitriangular Transform)
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
open LampStop.Octave
open LampStop.Octave.Rank
open LampStop.Octave.Half
open HiddenFollow.Phase

namespace Pair

def phase : Fin Trail.table.size := ⟨1,by decide⟩
def start (b d : Bool) (w : Word) :=
  Tag.state Trail.table entry (Trail.input false b false d w)
def first (b d : Bool) (w : Word) := CTS.next (CTS.next (CTS.next (start b d w)))
def before (n : Nat) (y : Row) : CTS.Config Trail.table :=
  ⟨entry,(y (-21)::layout.value y 0 n)++request (y (-19))⟩

def after (n : Nat) (y : Row) : CTS.Config Trail.table :=
  ⟨phase,layout.value y 0 n ++ List.replicate ((y (-32)).toNat+2*(y (-31)).toNat) true⟩

def events (n : Nat) (x : Row) : CTS.Config Trail.table :=
  let odd := frame x 1 (-21)
  let any := frame x 10 (-32)
  ⟨phase,layout.value (frame x 10) 0 n ++ request any ++ request (any && !odd)⟩

variable (b d : Bool) (w : Word)

theorem state3 : first b d w=⟨entry,(d::w)++request b⟩ := by
  rw [first,start,sweep]
  cases b <;> simp [request,CTS.next,Trail.table,readyPhase,entry] <;> decide

theorem state4 : CTS.next (first b d w)=⟨phase,w++request b++request d⟩ := by
  rw [state3]
  cases b <;> cases d <;> simp [request,CTS.next,Trail.table,entry,phase] <;> decide

theorem completeRead {x : Row} (k : layout.Keeps (frame x 10) 0 w)
    (q : Events x b d) : events w.length x=CTS.next (first b d w) := by
  rw [events,q.1,q.2,layout.recover k,state4]
  cases b <;> cases d <;> simp [request]

theorem result :
    let t := date b d w
    let x := board b d w
    let y := frame x t
    let z := frame x (t+19)
    let u := frame x (t+27)
    Head y false b false ∧ Blank y ∧ Mid z b d ∧ before w.length z=first b d w ∧
    Sum u b d ∧ after w.length u=CTS.next (first b d w) ∧
    events w.length z=CTS.next (first b d w) := by
  obtain ⟨h,l,_⟩ := contact (enter b d w).2
  obtain ⟨r,s,e⟩ := leave b d w
  dsimp only
  rw [Ruler.add,Ruler.add]
  change _ ∧ _ ∧ Mid (slotsAt b d w) b d ∧ before w.length (slotsAt b d w)=_ ∧
    Sum (frame (pulse b d w) 27) b d ∧ after w.length (frame (pulse b d w) 27)=_ ∧ _
  have k : layout.Keeps (slotsAt b d w) 0 w := wait b d w 19 (by decide)
  have v : layout.Keeps (frame (slotsAt b d w) 10) 0 w := by
    rw [slotsAt,←Ruler.add]
    exact wait b d w _ (by decide)
  rw [slotsAt,←Ruler.add] at s
  refine ⟨h,l,r,?_,s,?_,completeRead b d w v e⟩
  · rw [before,r.1,r.2.2.2.2,layout.recover k,state3]
  rw [after,layout.recover (wait b d w 27 (by decide)),s.1,s.2.1,state4]
  cases b <;> cases d <;> simp [request]

theorem intervention (h g : Bool) :
    let x := slotsAt b d w
    let z := edit x h g
    (∀j,j≠ -19 → j≠ -21 → x j=z j) ∧
    before w.length z=first h g w ∧
    events w.length z=CTS.next (first h g w) := by
  obtain ⟨a,i,m,k,r⟩ := trial b d w h g
  have u := k 0 (by decide)
  rw [Ruler.origin] at u
  exact ⟨fun j l q => (m j l q).symm,
    by rw [before,a,i,layout.recover u,state3],completeRead h g w (k 10 (by decide)) r⟩

theorem identified (t : Nat)
    (h : Spread.mark (frame (board b d w) t) 0)
    (p : ∀r<t,¬Spread.mark (frame (board b d w) r) 0) :
    after w.length (frame (board b d w) (t+27))=CTS.next (first b d w) := by
  obtain ⟨u,v⟩ := earliest b d w
  have k : t=date b d w := by
    have q : ¬t<date b d w := fun l => v _ l h
    have r : ¬date b d w<t := fun l => p _ l u
    omega
  rw [k]
  exact (result b d w).2.2.2.2.2.1

end Pair
end Rule30.TrackSpool.Quotient.Delay.Trail
