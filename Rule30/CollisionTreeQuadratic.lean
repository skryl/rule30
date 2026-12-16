import Rule30.CollisionTreeLimit

/-! Quadratic physical costs for the bounded halting family.
The alarm is the same fixed sixteen sites at every horizon. The
input row still depends on the horizon. -/
namespace Rule30.Collision.Tree.Ranges
open Polynomial Cutoff
variable {Q : Type}

def east (p : Q → Two.Instr Q) (k : Nat) (i : Q) : Int :=
  28+60*↑(Index.guards (nominal p k i))+326*↑(count p k i)-↑(nominal p k i)
def west (p : Q → Two.Instr Q) (k : Nat) (i : Q) := Cutoff.west (nominal p k i)

theorem installed (p : Q → Two.Instr Q) (s : Two.Config Q) (k : Nat) :
    row p s k=board (nominal p k s.pc) (program (data p s k)) := by
  rw [row,install,price]

theorem rightEdge (p : Q → Two.Instr Q) (s : Two.Config Q) (k : Nat) :
    Cutoff.east (nominal p k s.pc) (program (data p s k))=east p k s.pc := by
  rw [Cutoff.east,Index.origin,(timed _).2.2.1,fixed,east]
  omega

theorem exteriors (p : Q → Two.Instr Q) (s : Two.Config Q) (k : Nat) :
    HiddenTile.Restart.Past (row p s k) (west p k s.pc) ∧
    ∀j : Int,east p k s.pc≤j → row p s k j=Ruler.background (j-east p k s.pc) := by
  rw [installed,←rightEdge p s k]
  exact ⟨Cutoff.left _ _,Cutoff.right _ _⟩

theorem time (p : Q → Two.Instr Q) (s : Two.Config Q) (k : Nat) :
    Weighted.duration 1 (program (data p s k))=
      nominal p k s.pc+60*(running p s k).toNat := by
  rw [(atTime _ _ (score p s k)).1,price]

theorem quadratic (p : Q → Two.Instr Q) (k : Nat) (i : Q) :
    due (nominal p k i)≤192+46361*((k+1)*(k+1)) ∧
    east p k i-west p k i≤907+213490*↑((k+1)*(k+1):Nat) := by
  have z := limit p k i
  unfold east west Cutoff.west due Index.guards nominal
  omega

theorem exact (p : Q → Two.Instr Q) (s : Two.Config Q) (k t : Nat) :
    detector.fires (run (row p s k) t) ↔
      t=due (nominal p k s.pc) ∧ byTick p s k := by
  rw [row,direct _ (by rw [score];omega),price,score,←halt]
  omega

theorem bounded (p : Q → Two.Instr Q) (s : Two.Config Q) (k : Nat) :
    detector.eventually (row p s k) ↔ byTick p s k := by
  simp only [Detector.eventually,exact,exists_eq_left]

theorem equivalent (p : Q → Two.Instr Q) (s : Two.Config Q) (k : Nat) :
    detector.eventually (row p s k) ↔ detector.eventually (Tree.row p s k) := by
  rw [bounded,Tree.bounded]

theorem someRow (p : Q → Two.Instr Q) (s : Two.Config Q) :
    (∃k,detector.eventually (row p s k)) ↔ Halts (Two.step p) (Two.stopped p) s := by
  simp only [bounded,through,Halts]

theorem eight {n : Nat} (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n)) :
    (∃k,detector.eventually (row p s k)) ↔
      Halts CTS.next CTS.halted
        (CTS.initial (DoubleRelay.Bobbin.Track.Binary.source p)
          (DoubleRelay.Bobbin.Track.Binary.input p s)) :=
  (someRow p s).trans (DoubleRelay.Bobbin.Track.Binary.correct p s).symm

end Rule30.Collision.Tree.Ranges
