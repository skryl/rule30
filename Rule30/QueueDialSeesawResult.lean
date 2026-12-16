import Rule30.QueueDialSeesawClock

/-! The two inputs make an AND pair on the late contacts. Either input or both can be tested by literal diagnostic flips at the same instant. -/
namespace Rule30.Penta.Dial.Seesaw
open Rule30.Two.Feedback
open Five (Live Held packet act eval)
open Print (stepBy)
open Routing Routing.Op
open Control hiding Word Live
set_option maxRecDepth 5200
set_option maxHeartbeats 260000
set_option Elab.async false
variable {x y : Row} {a b c : Bool} {u v w : List Bool}
open Packet Stride Plan.Packed


def pin (k : Nat) : Int := -1-18*↑k
def test (x : Row) (k : Nat) (d e : Bool) : Row :=
  Quint.change (Quint.change (run x (39*k)) d (pin k)) e (pin k+3)

theorem located (c a b : Bool) (k : Nat) :
    spread.turn (stepBy (start c a b) k)=
      fun i => run (board c a b) (39*k) (i-(-pin k)) := by
  funext i
  change run (fun j => run (start c a b) (13*(3*k)) (j-6*↑(3*k:Nat))) 13
    (i+13-20)=run (fun j => run (start c a b) 13 (j-6)) (39*k) (i-(-pin k))
  rw [Recurrent.translate,←run_add,Recurrent.translate,←run_add,pin]
  congr 1 <;> omega

theorem testing (c a b : Bool) (k : Nat) (d e : Bool) :
    touch (spread.turn (stepBy (start c a b) k)) d e=
      fun i => test (board c a b) k d e (i-(-pin k)) := by
  rw [located,touch,test]
  have f (z : Row) (i j : Int) (p : Bool) :
      Quint.change (fun k => z (k-(-i))) p j=
        fun k => Quint.change z p (i+j) (k-(-i)) := by
    cases p
    · rfl
    funext k
    simp only [Quint.change,if_true]
    rw [Recurrent.toggle,Recurrent.toggle]
    split <;> split <;> first | rfl | omega
  rw [f,Int.add_zero,f]

theorem inputs (c a b : Bool) (j : Nat) :
    let x := board c a b
    let k := slot c j
    run x (39*k) (pin k)=state c a b j ∧ run x (39*k) (pin k+3)=(!b) := by
  have h := pins (openPin (phaseAt c a b j))
  rw [located] at h
  dsimp only at h
  rw [show ∀i:Int,0-(-i)=i by intro;omega,
    show ∀i:Int,3-(-i)=i+3 by intro;omega] at h
  exact h

theorem diagnostic (c a b : Bool) (j : Nat) (d e : Bool) :
    let x := test (board c a b) (slot c j) d e
    let i := pin (slot c j)
    let v := (state c a b j ^^ d) && (b ^^ e)
    run x 8 i=v ∧ run x 7 (i+1)=(!v) := by
  have h := pulse (openPin (phaseAt c a b j)) d e
  rw [testing,Recurrent.translate,Recurrent.translate,
    show ∀i:Int,0-(-i)=i by intro;omega,show ∀i:Int,1-(-i)=i+1 by intro;omega] at h
  exact h

theorem autonomous (c a b : Bool) (j : Nat) :
    let x := board c a b
    let k := slot c j
    let q := state c a b j
    run x (39*k) (pin k)=q ∧ run x (39*k) (pin k+3)=(!b) ∧
    run x (39*k+8) (pin k)=(q && b) ∧ run x (39*k+7) (pin k+1)=(!(q && b)) ∧
    run x (39*slot c (j+1)) (pin (slot c (j+1)))=result c q b := by
  have p := diagnostic c a b j false false
  simp only [test,Quint.change,Bool.false_eq_true,if_false] at p
  rw [←run_add,←run_add,Bool.xor_false,Bool.xor_false] at p
  have r : state c a b (j+1)=result c (state c a b j) b := by
    have m : result c (result c a b) b=a :=
      (by decide : ∀x y z:Bool,result x (result x y z) z=y) c a b
    unfold state Quint.pick
    split <;> split <;> first | rfl | exact m.symm | omega
  exact ⟨(inputs c a b j).1,(inputs c a b j).2,p.1,p.2,((inputs c a b (j+1)).1).trans r⟩

end Rule30.Penta.Dial.Seesaw
