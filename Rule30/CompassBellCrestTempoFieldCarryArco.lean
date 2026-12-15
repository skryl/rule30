import Rule30.CompassBellCrestTempoFieldCarryTrillGrowth

/-! A high-high moving test can write a permanent change back to the same orbit. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Arco
open Pulse (Word)
open Recur
open Choral
open Rule30.HiddenTile
open Fir (view)
open Ruler (frame)
open Trill (Shape head moveAt)


def face (x : Row) (k : Nat) := view (run x (10*k)) (↑k)
def Stable (x : Row) (s : Bool) := ∀k,Shape (face x k) s

variable {x : Row} {s : Bool}

theorem lower (h : Shape x true) : Lane .right x 9 (-3) := by
  refine ⟨by unfold Aligned;decide,⟨?_,⟨0,by decide,fun _ g => False.elim (Nat.not_lt_zero _ g)⟩⟩,?_⟩
  · intro i g
    change i<5 at g
    rw [h _ (by change _≤1;omega)]
    exact (show ∀j : Fin 5,Trill.head true (-3+↑j.val)=Form.right.word.testBit j.val by decide) ⟨i,g⟩
  intro i g
  rw [h _ (by change _≤1;omega),Trill.head,if_neg (by omega),stock]
  simp only [Bool.false_and,Bool.xor_false]
  exact bit.same (by omega)

theorem persistent (h : Shape x true) : Stable x true := by
  intro k i l
  change i≤1 at l
  have g := ((lower h).right k).1
  rw [face,view,show run x (10*k) (↑k+i)=frame x (10*k) (-3-9*↑k+(3+i)) by
    rw [frame];congr 1;omega]
  by_cases p : i< -3
  · rw [g.early _ (by omega),Trill.head,if_neg (by omega),stock]
    exact bit.same (by omega)
  have v := g.2.1.1 (3+i).toNat (by change _<5;omega)
  rw [show (↑(3+i).toNat:Int)=3+i by omega] at v
  rw [v]
  rcases show i= -3 ∨ i= -2 ∨ i= -1 ∨ i=0 ∨ i=1 by omega with rfl|rfl|rfl|rfl|rfl <;> decide

theorem later (h : Stable x s) (k : Nat) : Stable (face x k) s := by
  intro j
  have a : face (face x k) j=face x (k+j) := by
    funext i
    simp only [face,Fir.view_run,view,←run_add,Nat.left_distrib,Int.natCast_add,Int.add_assoc]
  rw [a]
  exact h _

theorem steady (h : Oak.Last x s) (k : Nat) : Stable (Trill.face x k) s := by
  intro j
  have a : face (Trill.face x k) j=Trill.face x (k+j) := by
    funext i
    simp only [face,Trill.face,Fir.view_run,view,←run_add,Nat.left_distrib,
      Int.natCast_add,Int.add_assoc,Nat.add_assoc]
  rw [a]
  exact Trill.steady h _

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Arco
