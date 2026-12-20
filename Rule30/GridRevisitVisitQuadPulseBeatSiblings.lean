import Rule30.GridRevisitVisitQuadPulseBeatPeriodic

/-!
Two live pulse counts in a single orbit. The later launch uses the same physical strip in moving coordinates. Its control cell can be reassigned without affecting any trit of the older count, including its terminal marker.
-/
namespace Rule30.Grid.Revisit.Visit
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
open Arithmetic (Unitriangular Transform)
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Quad.Pulse.Beat.Toggle
open Ruler (frame)

def lapse (m k : Nat) := 2*(2^(152*m)*k)
def restart (x : Row) (m k : Nat) := frame x (repeatTime m k)

variable {x y : Row} {b : Bool} {m j k : Nat}

theorem date (m k : Nat) : repeatTime m k=96*lapse m k := by
  unfold repeatTime epoch lapse
  omega

theorem larger (m : Nat) (p : 0<k) : m<lapse m k := by
  have l : 152*m<2^(152*m) := Nat.lt_two_pow_self
  have r := Nat.le_mul_of_pos_right (2^(152*m)) p
  unfold lapse;omega

theorem active (b : Bool) (j : Nat) : Status (frame (runFrom b) (96*j)) j b :=
  ((fixed b j 0).send).2.1

theorem Status.separated (h : Status (frame x (96*m)) j b)
    (e : ∀p : Int,p< -29 → x p=y p) (l : 2*m<j) :
    Status (frame y (96*m)) j b := by
  intro t d
  have r : (Field.register b).length≤12 := by cases b <;> decide
  rw [List.length_append,List.length_reverse,stack,Field.train_size] at d
  have a : amount j b≤j := by unfold amount;split <;> omega
  have equal (p : Int) (z : p≤2-↑(port j)) :
      frame (frame y (96*m)) t p=frame (frame x (96*m)) t p := by
    rw [←Ruler.add,←Ruler.add,Ruler.frame,Ruler.frame]
    apply light_cone
    intro i _ f
    exact (e i (by unfold port at z;omega)).symm
  have d' : t<((stack (amount j b)).reverse++Field.register b).length := by
    rw [List.length_append,List.length_reverse,stack,Field.train_size];exact d
  rw [←h t d',trit,trit,equal _ (by omega),equal _ (by omega)]

theorem siblings (b : Bool) (m k : Nat) (l : 0<k) :
    let v := restart (runFrom b) m k
    let j := lapse m k+m
    let y := frame v (96*m)
    v (-29)=b ∧ Status y j b ∧ Status y m b ∧
    ∀z,let w := frame (assign v z) (96*m);
        Status w j b ∧ Status w m z := by
  have f := all b m k
  have u := active b (lapse m k+m)
  rw [Nat.mul_add,←date,Ruler.add] at u
  refine ⟨f.1,u,f.2.1,fun z => ⟨?_,f.2.2 z⟩⟩
  exact u.separated (fun _ p => (if_neg (by omega)).symm) (by have := larger m l;omega)

theorem ordinary (m k : Nat) (p : 0<m) (l : 0<k) :
    let t := repeatTime m k
    let u := t+96*m+8
    let j := lapse m k+m
    Rule30.run (runFrom false) t (↑t-29)=false ∧
    Rule30.run (runFrom false) u (↑u+2-↑(port j))=true ∧
    Rule30.run (runFrom false) u (↑u+2-↑(port m))=true ∧
    ∀z,let y := Rec.trial (runFrom false) t (↑t-29) z;
        Rule30.run y (96*m+8) (↑u+2-↑(port j))=true ∧
        Rule30.run y (96*m+8) (↑u+2-↑(port m))=(!z) := by
  let t := repeatTime m k
  let v := restart (runFrom false) m k
  have between (n : Nat) : frame (frame v (96*m)) 8 (2-↑(port n))=
      Rule30.run (runFrom false) (t+96*m+8) (↑(t+96*m+8:Nat)+2-↑(port n)) := by
    rw [show v=frame (runFrom false) t from rfl,←Ruler.add,←Ruler.add,Ruler.frame]
    congr 1;omega
  have override (z : Bool) (n : Nat) : frame (frame (assign v z) (96*m)) 8 (2-↑(port n))=
      Rule30.run (Rec.trial (runFrom false) t (↑t-29) z) (96*m+8)
        (↑(t+96*m+8:Nat)+2-↑(port n)) := by
    let y := Rec.trial (runFrom false) t (↑t-29) z
    have e (d : Nat) (r : Int) : Rule30.run (assign v z) d r=Rule30.run y d (r+↑t) := by
      induction d generalizing r with
      | zero =>
        simp only [Rule30.run,assign,y,Rec.trial,v,restart,Ruler.frame,
          show (r+↑t=↑t-29)=(r= -29) by apply propext;omega]
        rfl
      | succ d ih =>
        rw [Rule30.run,Rule30.run,Rule30.step,Rule30.step,ih,ih,ih,show r-1+↑t=r+↑t-1 by omega,
          show r+1+↑t=r+↑t+1 by omega]
    rw [←Ruler.add,Ruler.frame,e]
    exact congrArg (Rule30.run y (96*m+8)) (by omega)
  obtain ⟨a,q,f,c⟩ := siblings false m k l
  have d : 0<lapse m k+m := by omega
  refine ⟨?_,(between _).symm.trans (q.raw d),(between _).symm.trans (f.raw p),fun z => ?_⟩
  · rw [restart,Ruler.frame,show (-29:Int)+↑(repeatTime m k)=↑(repeatTime m k)-29 by omega] at a
    exact a
  exact ⟨(override z _).symm.trans ((c z).1.raw d),(override z _).symm.trans ((c z).2.raw p)⟩

end Quad.Pulse.Beat.Toggle

end Rule30.Grid.Revisit.Visit
