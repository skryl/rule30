import Rule30.BobbinRelayRailTwinQuartetLines
import Rule30.BobbinRelayRailTwinQuartetAdder

/-! Every partial sum and every carry on the same unmodified orbit. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.Adder
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3500

def program : Line.Script := fun _=>word
def body (u v : Bits) (j : Nat) := Line.field program u v 0 j

theorem uniform : Line.Uniform program 17353 12975 :=
  ⟨fun _=>rfl,fun _=>rfl,fun _=>aligned,rfl⟩

theorem shape (u v : Bits) (j : Nat) : Closure.Form (body u v j) (17353*j) (12975*j) :=
  uniform.layout u v 0 j

theorem correct (u v : Bits) (c : Bool) (i : Nat) :
    Line.Correct program u v (fun k=>input (carryIn u v c k) false)
      (fun k=>i+tally (result u v c) k) := by
  intro k
  refine ⟨(update _ _ _).1,?_⟩
  rw [Nat.add_assoc]
  exact congrArg (fun n=>i+(tally (result u v c) k+n)) (update _ _ _).2

variable {u v : Bits} {x s : Tape} {n i k j r : Nat} {c : Bool}

theorem projection (e : r%15=6) (l : k<j) (a : i<17353) (u v : Bits) (s : Tape) :
    Closure.prepare r (body u v j s) (17353*k+i)=(Line.pinout word i).read (u k) (v k) :=
  uniform.raw e l a u v s

theorem run (h : AtLabel x n i (input c false)) (d : drop x n=body u v j s) :
    AtLabel (steps x (12975*j)) (n+17353*j) (i+tally (result u v c) j)
      (input (carryIn u v c j) false) ∧
    drop (steps x (12975*j)) (n+17353*j)=s := by
  have z := uniform.execute (k:=0) (correct u v c i) h d
  rw [Nat.zero_add] at z
  exact z

theorem visit (h : AtLabel x n i (input c false)) (d : drop x n=body u v j s) (l : k≤j) :
    AtLabel (steps x (12975*k)) (n+17353*k) (i+tally (result u v c) k)
      (input (carryIn u v c k) false) ∧
    drop (steps x (12975*k)) (n+17353*k)=Line.field program u v k (j-k) s :=
  uniform.visit (correct u v c i) h d l

theorem read (h : AtLabel x n i (input c false)) (d : drop x n=body u v j s) (l : k<j) :
    steps x (12975*k+(10443+(15*(i+tally (result u v c) k)+13)))
      (n+17353*k+13954)=result u v c k := by
  obtain ⟨p,q⟩ := visit h d (Nat.le_of_lt l)
  rw [show j-k=j-k-1+1 by omega,Line.field] at q
  rw [steps_add]
  exact visible p q

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.Adder
