import Rule30.CollisionTreeAlarm
import Rule30.CollisionPolynomialContact

/-! The physical interface for bounded two-counter programs.
The tails and threshold only depend on the control table, entry
label and instruction budget. Each product has a live contact. -/
namespace Rule30.Collision.Tree
open Polynomial Cutoff
variable {Q : Type}

def east (p : Q → Two.Instr Q) (k : Nat) (i : Q) :=
  Cutoff.east (budget p k i) (program (leaves p k i [] []))

theorem installed (p : Q → Two.Instr Q) (k : Nat) (i : Q) (x y : Word) :
    panel p k i x y=board (budget p k i) (program (leaves p k i x y)) := by
  rw [panel,install,constant]

theorem bounds (p : Q → Two.Instr Q) (k : Nat) (i : Q) (x y : Word) :
    Cutoff.east (budget p k i) (program (leaves p k i x y))=east p k i := by
  rw [east,Cutoff.east,Cutoff.east,Index.origin,Index.origin,(timed _).2.2.1,(timed _).2.2.1]
  unfold leaves
  rw [shape p k i x y [] [] [] [] rfl]

theorem exteriors (p : Q → Two.Instr Q) (k : Nat) (i : Q) (x y : Word) :
    HiddenTile.Restart.Past (panel p k i x y) (Cutoff.west (budget p k i)) ∧
    ∀j : Int, east p k i≤j → panel p k i x y j=Ruler.background (j-east p k i) := by
  rw [installed,←bounds p k i x y]
  exact ⟨Cutoff.left _ _,Cutoff.right _ _⟩

theorem contact (p : Q → Two.Instr Q) (k : Nat) (i : Q) (x y : Word)
    (a b : Poly) (u v : Word) (h : leaves p k i x y=full a u v false b) :
    run (panel p k i x y) (date a u)
      (atBit (budget p k i) a u (tailCode v false b)+8)=u.all id := by
  rw [installed,h]
  exact Polynomial.live _ _ _ _ _ _

theorem diagnostic (p : Q → Two.Instr Q) (k : Nat) (i : Q) (x y : Word)
    (a b : Poly) (u v : Word) (h : leaves p k i x y=full a u v false b) (d : Bool) :
    let z := panel p k i x y
    let j := atBit (budget p k i) a u (tailCode v false b)
    Packet.Has (run (Lace.set (run z (date a u)) j d) 216) (j-110) 16
      (Packet.trit.state (Weighted.act 2 (Lace.phase d))) := by
  dsimp only
  rw [installed,h]
  exact Polynomial.pulse _ _ _ _ _ _ _

theorem rowTime (p : Q → Two.Instr Q) (s : Two.Config Q) (k t : Nat) :
    detector.fires (run (row p s k) t) ↔ t=due (budget p k s.pc) ∧ byTick p s k := by
  rw [row,exact,state,heights,heights]

end Rule30.Collision.Tree
