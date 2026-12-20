import Rule30.BobbinLogicTailBoundaryPulsePostProbe

/-! A fixed low at site −589 steers a running phase-aligned
countdown into the final plate. No information about the rest of
the incoming count is needed after seven pulses. -/
namespace Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Post
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open Three (western)
open Ruler (frame)
open Twin.Stage
set_option maxHeartbeats 400000
set_option maxRecDepth 10000
set_option Elab.async false

namespace Probe
def pre := parse "1000111000111101110110100110110"
def slab (b : Bool) := prefixTape pre (switch b stock)
theorem width : Field.width pre=542 := rfl

theorem ordinary : slab true=stock := by
  have append (u v : List Bool) (s : Tape) :
      prefixTape (u++v) s=prefixTape u (prefixTape v s) := by
    induction u with
    | nil => rfl
    | cons b u ih => rw [List.cons_append,prefixTape,prefixTape,ih]
  rw [slab,clear,←append,show pre++pattern=program by rfl]
  exact copies.symm

theorem one (b : Bool) (j : Nat) :
    slab b j=if j=553 then b else stock j := by
  rw [←ordinary,slab,slab]
  by_cases l : j<Field.width pre
  · rw [if_neg (by rw [width] at l;omega)]
    exact Field.early _ _ _ _ l
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
  rw [Field.late,Field.late,only,width]
  simp only [show (542+j=553)=(j=11) by apply propext;omega]

variable {x : Row} {i : Nat}

def supplied (x : Row) := Shows x 36 (stack 7).reverse
def primed (x : Row) := supplied x ∧ drop (western x) 36=stock

theorem activated (h : primed x) :
    supplied (force x 589 false) ∧ drop (western (force x 589 false)) 36=slab false := by
  refine ⟨?_,?_⟩
  · intro t l
    have s : ∀z : Int,1-↑(36:Nat)≤z → frame (force x 589 false) t z=frame x t z := by
      intro z e
      refine Ruler.same (a:=z) ?_ t z (Int.le_refl _)
      intro r l
      rw [force,if_neg (by omega)]
    rw [trit,s _ (by omega),s _ (by omega)]
    exact h.1 t l
  · funext j
    rw [one,←h.2,drop,western,force,drop,western]
    simp only [show (-↑(36+j:Nat):Int)= -↑(589:Nat) ↔ j=553 by omega]

theorem triggered (h : supplied x) (s : drop (western x) 36=slab false) :
    Echo.At x 668 1 := by
  have v := view x 200
  have u := (v.history (w:=36) (u:=(stack 7).reverse) (by decide) (by decide)).mpr h
  have f : Distance (crop x 200) (200+36) 7 := by
    rw [Future,List.length_reverse,List.reverse_reverse,stack,train_size] at u
    exact u
  have a := contact (j:=0) (s:=stock) (by decide) pre f ((v.tail (by decide)).trans s)
  rw [width,show 200+36+542+90=200+668 by rfl] at a
  exact ⟨by decide,(v.history (by decide) (by decide)).mp a.1,
    (v.tail (by decide)).symm.trans a.2⟩

theorem shifted (a : Echo.At x 668 1) :
    Echo.At (HiddenTile.Fir.view (Rule30.run x 48) (-584)) 36 0 := by
  have g := Meet.skip a.stored
  rw [List.length_reverse,stack,train_size,show 12*(4*1)=48 by rfl] at g
  refine ⟨by decide,?_,?_⟩
  · change Shows (HiddenTile.Fir.view (Rule30.run x 48) (-584)) 36 fence
    intro t l
    rw [←g t l,trit,trit,←Ruler.add,Ruler.frame,Ruler.frame,
      Ruler.frame,Ruler.frame,HiddenTile.Fir.view_run,HiddenTile.Fir.view,HiddenTile.Fir.view,
      ←run_add,show -584+(2-↑(36:Nat)+↑t:Int)=2-↑(668:Nat)+↑(48+t:Nat) by omega,
      show -584+(1-↑(36:Nat)+↑t:Int)=1-↑(668:Nat)+↑(48+t:Nat) by omega]
  · have v := hold a (show 48≤48*1 by decide)
    rw [show 48=12*4 by rfl,multiple,stack,Field.cycle stable] at v
    funext j
    rw [drop,western,HiddenTile.Fir.view,←congrFun v j,drop,western,Ruler.frame,
      show -584+ -↑(36+j:Nat)= -↑(668+j:Nat)+(↑(12*4:Nat):Int) by omega]

theorem report (h : primed x) :
    detector.fires (Rule30.run (HiddenTile.Fir.view (force x 589 false) (-584)) 1488) := by
  have a := activated h
  have g := raised (m:=0) (shifted (triggered a.1 a.2))
  rw [HiddenTile.Fir.view_run,←run_add] at g
  rw [HiddenTile.Fir.view_run]
  exact g

end Probe
end Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Post
