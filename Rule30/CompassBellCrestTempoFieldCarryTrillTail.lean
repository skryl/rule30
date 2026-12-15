import Rule30.CompassBellCrestTempoFieldCarryTrillFollow

/-! The responsive moving reader follows the 010 tail of the generated tag commands forever. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Trill
open Pulse (Word)
open Recur
open Choral
open Lilt (pulse)
open Rule30.HiddenTile
open Two.Feedback.Five
open Fir (view)
open Ruler (frame)


def stamp (j : Nat) := 30*(j/3)+slot (j%3)
def seq (w : Word) := Duet.tape (Duet.data w)
def startTurn (w : Word) := Coda.last w 1+1
def tail (w : Word) := Chime.current (seq w) (startTurn w)

variable {x : Row} {s e f : Bool} {k i t : Nat} {w : Word}

theorem exactFlags (h : Oak.Last x s) (t : Nat) :
    seen x t ↔ ∃j,t=stamp j := by
  constructor
  · intro p
    let k := t/30
    have u : t=30*k+t%30 := by unfold k;omega
    rw [u,flags h _ (by omega)] at p
    rcases p with p|p|p
    · exact ⟨3*k,by unfold stamp slot;split <;> omega⟩
    · exact ⟨3*k+1,by unfold stamp slot;split <;> first | omega | split <;> omega⟩
    · exact ⟨3*k+2,by unfold stamp slot;split <;> first | omega | split <;> omega⟩
  rintro ⟨j,rfl⟩
  exact (moving h (j/3) (show j%3<3 by omega)).1

theorem menu (w : Word) (k : Nat) (l : i<3) :
    Chime.menu (seq w) (startTurn w+3*k+i)=second i := by
  have b : (seq w).length+2=startTurn w := by rw [seq,Duet.length,startTurn,Coda.last]
  rw [Chime.tailMenu _ _ (by omega),Chime.tick,second]
  congr 1
  apply propext
  omega

theorem cycle (w : Word) (k : Nat) :
    Chime.current (seq w) (startTurn w+3*k)=tail w := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Chime.current] at ih
    rw [Chime.current,show startTurn w+3*(k+1)=startTurn w+3*k+2+1 by omega,
        Recur.state,menu _ _ (by decide),Recur.state,menu _ _ (by decide),
        Recur.state,show Chime.menu (seq w) (startTurn w+3*k)=false from menu w k (i:=0) (by decide),ih]
    cases tail w <;> rfl

theorem values (w : Word) (k : Nat) (l : i<3) :
    Chime.current (seq w) (startTurn w+3*k+i)=first (tail w) i := by
  have r := cycle w k
  unfold Chime.current at r ⊢
  rcases show i=0 ∨ i=1 ∨ i=2 by omega with rfl|rfl|rfl
  · exact r
  · rw [Recur.state,show Chime.menu (seq w) (startTurn w+3*k)=false from menu w k (i:=0) (by decide),r]
    cases tail w <;> rfl
  rw [Recur.state,menu _ _ (by decide),Recur.state,show Chime.menu (seq w) (startTurn w+3*k)=false from menu w k (i:=0) (by decide),r]
  cases tail w <;> rfl

theorem turn (h : Oak.Last x (Recur.flip (tail w) e f)) (j : Nat) :
    Read x (stamp j) (Recur.flip (Chime.current (seq w) (startTurn w+j)) e f)
      (Chime.menu (seq w) (startTurn w+j)) := by
  have l : j%3<3 := by omega
  rw [show startTurn w+j=startTurn w+3*(j/3)+j%3 by omega,menu _ _ l,values _ _ l]
  have r : Recur.flip (first (tail w) (j%3)) e f=first (Recur.flip (tail w) e f) (j%3) := by
    unfold first
    split
    · rfl
    cases tail w <;> cases e <;> cases f <;> decide
  rw [r]
  exact moving h _ l

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Trill
