import Rule30.QueueDialSeesawReturn

/-! Two choices of ordinary commands after the comparison. One restores the original register. The other toggles its first bit exactly when its second bit is high. -/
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


def word (change : Bool) : List Bool :=
  if change then [false,false,true] else [false,true,false,true]

def cost (change : Bool) := 1+(word change).length
def result (change a b : Bool) := if change then a ^^ b else a
def load (change : Bool) (y : Row) := deck (Five.load (word change) y)

theorem length (c : Bool) : cost c=(if c then 4 else 5) := by decide +revert
theorem permutation (c a b : Bool) :
    Five.eval (word c) (phase a b false false)=Quint.encode (result c a b) b := by
  decide +revert +kernel

theorem compare (h : Held x (deck y) (Quint.encode a b)) :
    run x 13 (-7)=a ∧ run x 13 (-4)=(!b) ∧ run x 21 (-7)=(a && b) ∧
    run x 20 (-6)=(!(a && b)) := by
  have g := openPin h
  have p := pulse g false false
  rw [Bool.xor_false,Bool.xor_false] at p
  change run (fun i => run x 13 (i+13-20)) 8 0=(a && b) ∧
    run (fun i => run x 13 (i+13-20)) 7 1=(!(a && b)) at p
  simp only [show ∀i:Int,i+13-20=i-7 by intro;omega] at p
  rw [Recurrent.translate,←run_add,Recurrent.translate,←run_add] at p
  exact ⟨(pins g).1,(pins g).2,p⟩

theorem complete (h : Held x (load c y) (Quint.encode a b)) :
    Held (stepBy x (cost c)) y (Quint.encode (result c a b) b) := by
  have r : Live (stepBy x 1) (word c) y (phase a b false false) := block h
  rw [cost,Print.split,←permutation]
  exact r.finish

theorem restored (h : Held x (load false y) (Quint.encode a b)) :
    run x 21 (-7)=(a && b) ∧ Held (stepBy x 5) y (Quint.encode a b) :=
  ⟨(compare h).2.2.1,complete h⟩

theorem toggled (h : Held x (load true y) (Quint.encode a b)) :
    run x 21 (-7)=(a && b) ∧ Held (stepBy x 4) y (Quint.encode (a ^^ b) b) :=
  ⟨(compare h).2.2.1,complete h⟩

end Rule30.Penta.Dial.Seesaw
