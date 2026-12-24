import Rule30.CouplerStripeSelectBankCascadeChain

/-! Every departure has two adjacent copies of the freshly
written bit. One lies on the exact rightward path to the next
input. The path and its continuation to D are sensitive to this
copy with the eastern suffix held fixed. -/
namespace Rule30.WriteChain.Select.Bank.Cascade
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
open Strip.Head.Train.Compare.Order.Bridge.Bank
open Strip.Head.Train.Compare.Order.Bridge.Bank.Rail (east mask shadow)

attribute [local irreducible] Carrier.ray first leave index

def port (x : Row) (s n : Nat) := sender (index x s n) (index x s (n+1))

def bias (x : Row) (s t n : Nat) :=
  mask (ray x (leave x s t n+2)) (port x s n) (flight x s n)

variable {x : Row} {s n t i j u d : Nat} {q : Bool}

theorem copies (f : Relay.Fire x i u q) (j : Nat) :
    ray x (u+2) (sender i j)=q := by
  unfold sender
  split
  · rw [show (↑(i+4:Nat):Int)=↑i+4 by omega]
    exact f.2.1.1
  rw [show (↑(i+3:Nat):Int)=↑i+3 by omega]
  exact f.2.2.1

theorem atPort (h : Loaded x s) (t n : Nat) :
    ray x (leave x s t n+2) (port x s n)=command x s t n :=
  copies (emitsAt h _ _) _

theorem spacing (h : Loaded x s) (n : Nat) :
    index x s (n+1)=port x s n+2*flight x s n+2 := geometry (separated h n)

theorem reaches (h : Loaded x s) (t n : Nat) :
    Relay.feed x (arrive x s t n) (index x s (n+1))=
      (command x s t n ^^ bias x s t n) := by
  have f : (↑(index x s (n+1)):Int)-2=Rail.travel (port x s n) (flight x s n) := by
    unfold Rail.travel
    have a := spacing h n
    omega
  rw [Relay.feed,Strip.Head.Train.Compare.Order.Bridge.Bank.source,
    arrive,Carrier.add x (leave x s t n+2),f,Rail.path,atPort h,bias]

def Sensitive (z : Row) (i j d : Nat) :=
  ∀y : Row,east y z i →
    ray y d (↑j-2)=(y i ^^ mask z i d) ∧
    ray y d (↑j-1)=ray z d (↑j-1) ∧
    ray y d j=ray z d j ∧
    memory y j (d+1)=memory z j (d+1) ∧
    ray y (d+3) (↑j+4:Int)=(y i ^^ mask z i (d+3))

theorem isolated (z : Row) (b : j=i+2*d+2) : Sensitive z i j d := by
  intro y e
  have a : (↑j:Int)-2=Rail.travel i d := by unfold Rail.travel;omega
  have w : (↑j:Int)+4=Rail.travel i (d+3) := by unfold Rail.travel;omega
  refine ⟨?_,shadow e d _ (by unfold Rail.travel;omega),shadow e d _ (by unfold Rail.travel;omega),?_,?_⟩
  · rw [a,Rail.path,Rail.unchanged e]
  · refine Prod.ext ?_ ?_
    · exact shadow e (d+2) ((↑j:Int)+3) (by unfold Rail.travel;omega)
    exact shadow e (d+2) ((↑j:Int)+4) (by unfold Rail.travel;omega)
  rw [w,Rail.path,Rail.unchanged e]

theorem sensitive (h : Loaded x s) (t n : Nat) :
    Sensitive (ray x (leave x s t n+2)) (port x s n)
      (index x s (n+1)) (flight x s n) :=
  isolated _ (spacing h _)

end Rule30.WriteChain.Select.Bank.Cascade
