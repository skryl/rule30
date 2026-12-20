import Rule30.BobbinLogicTailBoundaryPulsePostBreak

/-! During all complete positive cycles, every tick of the detector's
western neighborhood is protected by the ordinary 12-tick drive. -/
namespace Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Post
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open Three (western)
open Ruler (frame)
set_option maxHeartbeats 400000
set_option maxRecDepth 10000
set_option Elab.async false

variable {x y : Row} {w i t m j : Nat} {r : Int}

theorem shield (h : ∀k : Int,k≤ -(w:Int) → x k=y k)
    (t : Nat) (l : r+2*↑t≤ -(w:Int)) : frame x t r=frame y t r := by
  induction t generalizing r with
  | zero => rw [Ruler.origin,Ruler.origin];exact h r (by omega)
  | succ t ih =>
    rw [Three.drift,Three.drift,ih (by omega),ih (by omega),ih (by omega)]

theorem steady (a : At x w i) (l : t<48*i) (q : r+22≤ -(w:Int)) :
    frame x (t+12) r=frame x t r := by
  have h (k : Nat) (e : 12*k≤48*i) : drop (western (frame x (12*k))) w=stock := by
    rw [hold a e,multiple,stack,Field.cycle stable]
  let k := t/12
  let d := t%12
  have u := h k (by unfold k;omega)
  have v := h (k+1) (by unfold k;omega)
  rw [show t+12=12*(k+1)+d by unfold k d;omega,
    show t=12*k+d by unfold k d;omega,Ruler.add,Ruler.add]
  apply shield (w:=w) _ _ (by unfold d;omega)
  intro j lj
  have g := congrFun (v.trans u.symm) ((-j).toNat-w)
  rw [drop,drop,western,western,show -↑(w+((-j).toNat-w):Nat)=j by omega] at g
  exact g

theorem drive (z₀ : At x 36 (14*m)) (l : t<start m) (q : r+↑t≤ -586) :
    frame x (t+12) r=frame x t r := by
  let j := t/1896
  have h : j<m := by unfold start at l;unfold j;omega
  have a := walk z₀ (Nat.le_of_lt h)
  rw [show 14*(m-j)=14*(m-j-1)+11+3 by omega] at a
  let u := t%1896
  have e : t=start j+u := by unfold start u j;omega
  rw [e,Nat.add_assoc,Ruler.add _ (start j),Ruler.add _ (start j)]
  have s : r+↑(start j)+↑u≤ -586 := by omega
  by_cases p : u<456
  · exact steady a (by omega) (by omega)
  by_cases z : u<912
  · rw [show u=456+(u-456) by omega,Nat.add_assoc,
      Ruler.add _ 456,Ruler.add _ 456]
    exact steady a.shift (by omega) (by omega)
  by_cases v : u<1368
  · rw [show u=912+(u-912) by omega,Nat.add_assoc,
      Ruler.add _ 912,Ruler.add _ 912]
    have b := a.shift.shift
    rw [←Ruler.add] at b
    exact steady b (by omega) (by omega)
  rw [show u=1368+(u-1368) by omega,Nat.add_assoc,
    Ruler.add _ 1368,Ruler.add _ 1368]
  exact steady (three a) (by unfold u;omega) (by omega)

theorem avoided (z₀ : At x 36 (14*m)) (l : t<start m) : ¬detector.fires (Rule30.run x t) := by
  apply forbidden
  have z := drive z₀ (r:=-795-↑t) l (by omega)
  rw [Ruler.frame,Ruler.frame,Int.sub_add_cancel,
    show -795-↑t+↑(t+12:Nat)= -795+(↑(12:Nat):Int) by omega,run_add] at z
  exact z

theorem guarded (l : t<start m) (q : r+↑t≤ -586) :
    frame (input m) (t+12) r=frame (input m) t r := drive (boot m) l q

theorem silent (l : t<start m) : ¬detector.fires (Rule30.run (input m) t) :=
  avoided (boot m) l

end Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Post
