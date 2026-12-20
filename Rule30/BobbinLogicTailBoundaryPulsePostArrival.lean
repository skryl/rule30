import Rule30.BobbinLogicTailBoundaryPulsePostArray

/-! Transfer to the physical clock. The first 54 pulses line
the fence up with the same stationary detector for every length.
Each preceding miss adds exactly one full clock period. -/
namespace Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Post
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open Three (western)
open Ruler (frame)
open Twin.Stage
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
set_option Elab.async false

namespace Request

variable {x : Row} {k j t : Nat}

def Left (x : Row) := drop (western x) 684=stock
def Pulses (x : Row) (k : Nat) := Shows x 684 (stack k).reverse
def date (j : Nat) := 648+Post.start j
def alarmTime (j : Nat) := date j+1440

theorem fewer (q : Pulses x k) (l : j≤k) : Pulses x j := by
  rw [Pulses,show k=k-j+j by omega,stack,append_train,List.reverse_append] at q
  exact Meet.take q

theorem held (w : Left x) (q : Pulses x k) :
    drop (western (frame x (12*k))) 684=stock := by
  let n := 100+24*k
  have v := view x n
  have f := (v.history (w:=684) (u:=(stack k).reverse)
    (by decide) (by rw [List.length_reverse,stack,train_size];unfold n;omega)).mpr q
  rw [Future,List.length_reverse,List.reverse_reverse,stack,train_size] at f
  rw [←(v.advance (12*k)).tail (by unfold n;omega),Repeat.before,f,
    v.tail (by omega),show drop _ _=_ from w,Field.cycle stable]

theorem protectedTick (w : Left x) (q : Pulses x k) (l : t<12*k) :
    ¬detector.fires (Rule30.run x t) := by
  have g : frame x (t+12) (-795-↑t)=frame x t (-795-↑t) := by
    let h := t/12
    let d := t%12
    have a := held w (fewer (j:=h) q (by unfold h;omega))
    have b := held w (fewer (j:=h+1) q (by unfold h;omega))
    have e (z : Int) (u : z≤ -(↑(684:Nat):Int)) :
        frame x (12*(h+1)) z=frame x (12*h) z := by
      have r := congrFun (b.trans a.symm) ((-z).toNat-684)
      rw [drop,drop,western,western,show -↑(684+((-z).toNat-684):Nat)=z by omega] at r
      exact r
    have y := shield (w:=684) e d (r:=-795-↑t) (by unfold d;omega)
    rw [←Ruler.add,←Ruler.add,show 12*(h+1)+d=t+12 by unfold h d;omega,
      show 12*h+d=t by unfold h d;omega] at y
    exact y
  apply forbidden
  rw [Ruler.frame,Ruler.frame,Int.sub_add_cancel,
    show -795-↑t+↑(t+12:Nat)= -795+(↑(12:Nat):Int) by omega,run_add] at g
  exact g

theorem arrived (w : Left x) (h : Reset.Stored x 684 (amount j)) :
    Echo.At (Rule30.run x 648) 36 (14*j) := by
  rw [Reset.Stored,amount,show 54+56*j=4*(14*j)+54 by omega,stack,
    append_train,List.reverse_append,List.append_assoc,←stack,←stack] at h
  have z := Meet.skip h
  rw [List.length_reverse,stack,train_size,show 12*54=648 by rfl] at z
  have u := held w (k:=54) (Meet.take h)
  refine ⟨by decide,?_,?_⟩
  · intro t l
    rw [←z t l,trit,trit,←Ruler.add,Ruler.frame,Ruler.frame,Ruler.frame,Ruler.frame,
      ←run_add,show (2-↑(36:Nat)+↑t:Int)=2-↑(684:Nat)+↑(648+t:Nat) by omega,
      show (1-↑(36:Nat)+↑t:Int)=1-↑(684:Nat)+↑(648+t:Nat) by omega]
  · funext i
    rw [←congrFun u i,drop,drop,western,western,Ruler.frame,
      show -↑(684+i:Nat)+↑(12*54:Nat)= -↑(36+i:Nat) by omega]

theorem transmit (w : Left x) (h : Reset.Stored x 684 (amount j)) :
    (∀t,t<date j → ¬detector.fires (Rule30.run x t)) ∧
    detector.fires (Rule30.run x (alarmTime j)) := by
  have a := arrived w h
  refine ⟨fun t l => ?_,?_⟩
  · by_cases v : t<648
    · exact protectedTick w (k:=amount j) (Meet.take h) (by unfold amount;omega)
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt v)
    rw [run_add]
    exact avoided a (by unfold date at l;omega)
  rw [alarmTime,date,Nat.add_assoc,run_add]
  exact raised a

end Request
end Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Post
