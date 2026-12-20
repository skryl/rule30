import Rule30.LampStopEchoBreak

/-!
There is no divisibility condition on the number of pulses.
A perpetual idle input keeps every sufficiently western physical
detector silent. A finite input gives the same silence through
at least the length of its leading pulse train.
-/
namespace Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Stop
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open Three (western)
open Ruler (frame)
open Twin.Stage
set_option maxHeartbeats 4600000
set_option maxRecDepth 8000
set_option Elab.async false

def Armed (x : Row) (w B : Nat) :=
  2≤w ∧ Reset.Stored x w B ∧ drop (western x) w=stock
def Dormant (x : Row) (w : Nat) :=
  2≤w ∧ (∀k, Shows x w (stack k).reverse) ∧ drop (western x) w=stock

variable {x : Row} {w B t i : Nat} {r j : Int}

theorem hold (e : 2≤w) (h : Shows x w (stack B).reverse)
    (d : drop (western x) w=stock) (l : t≤12*B) :
    drop (western (frame x t)) w=fillTrace (strip t) stock := by
  let n := 100+24*B
  have v := view x n
  have f := (v.history e (u:=(stack B).reverse)
    (by rw [List.length_reverse,stack,train_size];unfold n;omega)).mpr h
  rw [Future,List.length_reverse,List.reverse_reverse,stack,train_size,←stack,←multiple] at f
  rw [←(v.advance t).tail (by unfold n;omega),Repeat.before,Toggle.early f (by omega),
    v.tail (by omega),d]

theorem steady (e : 2≤w) (h : Shows x w (stack B).reverse)
    (d : drop (western x) w=stock) (l : t<12*B) (q : r+22≤ -(w:Int)) :
    frame x (t+12) r=frame x t r := by
  have a (k : Nat) (b : 12*k≤12*B) : drop (western (frame x (12*k))) w=stock := by
    rw [hold e h d b,multiple,stack,Field.cycle stable]
  let k := t/12
  let m := t%12
  have u := a k (by unfold k;omega)
  have v := a (k+1) (by unfold k;omega)
  rw [show t+12=12*(k+1)+m by unfold k m;omega,
    show t=12*k+m by unfold k m;omega,Ruler.add,Ruler.add]
  apply Post.shield (w:=w) _ _ (by unfold m;omega)
  intro j lj
  have g := congrFun (v.trans u.symm) ((-j).toNat-w)
  rw [drop,drop,western,western,show -↑(w+((-j).toNat-w):Nat)=j by omega] at g
  exact g

theorem still (e : 2≤w) (h : Shows x w (stack B).reverse)
    (d : drop (western x) w=stock) (l : t<12*B) (q : j+↑w≤ -23) :
    ¬Fires (Rule30.run x t) j := by
  have a (i : Int) (p : i≤j+1) :
      frame (Rule30.run x t) 12 i=Rule30.run x t i := by
    have z := steady e h d (r:=i-↑t) l (by omega)
    rw [Ruler.frame,Ruler.frame,Int.sub_add_cancel,show i-↑t+↑(t+12:Nat)=i+↑(12:Nat) by omega,run_add] at z
    exact z
  rw [Fires,a _ (by omega),a _ (by omega)]
  simp

theorem quiet (a : Dormant x w) (j : Int) (q : j+↑w≤ -23) (t : Nat) :
    ¬Fires (Rule30.run x t) j :=
  still a.1 (a.2.1 (t+1)) a.2.2 (by omega) q

theorem prior (a : Armed x w B) (q : j+↑w≤ -23) (l : t<12*B) :
    ¬Fires (Rule30.run x t) j :=
  still a.1 (B:=B) (Meet.take a.2.1) a.2.2 l q

theorem wait (a : Armed x w B) (h : i≤B) : Armed (frame x (12*i)) w (B-i) := by
  have g := a.2.1
  rw [Reset.Stored,show B=B-i+i by omega,stack,append_train,List.reverse_append,
    List.append_assoc] at g
  have y := Meet.skip g
  rw [List.length_reverse,train_size] at y
  refine ⟨a.1,y,?_⟩
  rw [hold a.1 (B:=B) (Meet.take a.2.1) a.2.2 (by omega),multiple,stack,Field.cycle stable]

theorem empty (a : Armed x w B) : At (frame x (12*B)) w 0 := by
  have p := wait a (Nat.le_refl _)
  rw [Nat.sub_self] at p
  exact ⟨p.1,p.2.1,p.2.2⟩

end Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Stop
