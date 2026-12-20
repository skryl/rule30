import Rule30.SelectorWeightedMeasure
import Rule30.HiddenTileFirCore

/-!
Uniform timing and phase of the zero count on Echo. Four ticks
after the data are inserted, the physical port is at ray 36 and
the charge is 56 times a number increasing with the zero count.
Both the idle receiver and the right exterior are fixed.
-/
namespace Rule30.Selector.Weighted
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Field.Write
open TwentyThree.ArrayBit.Parallel.Ripple (history)
set_option maxHeartbeats 2000000
set_option maxRecDepth 9000
set_option Elab.async false
set_option exponentiation.threshold 2048

variable {x y s a : Tape} {n i j k m u r : Nat} {b c d : Bool} {w : List Nat}
open Grid.Revisit.Visit
open Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane
open Ruler (frame)
open Three (western)
open Quad.Pulse.Beat.Toggle.Meet (fence)

namespace Measure
open Quad.Pulse.Beat.Toggle (Shows trit)
open Field.Saturate
variable {v : List Bool}
open HiddenTile.Fir (view_run)
open Quad.Pulse.Beat

def supply (v : List Bool) := stock v Echo.stock
def row (v : List Bool) :=
  HiddenTile.Fir.view (RingScan.row (steps (supply v) 8)) (40-↑(length v.length))

theorem pop (v : List Bool) :
    Distance (supply v) (length v.length) 1 ∧
    Future (steps (supply v) 12) (length v.length) ((stack (56*units v)).reverse++fence) ∧
    drop (steps (supply v) 12) (length v.length)=Echo.stock := by
  obtain ⟨h,d⟩ := incoming v Echo.stock
  rw [Nat.add_comm 1,stack,append_train history (56*units v) 1,List.reverse_append,
    List.append_assoc] at h
  obtain ⟨p,f⟩ := Live.split h
  rw [Fifteen.At,Field.train_size] at p
  rw [Field.train_size] at f
  refine ⟨p,f,?_⟩
  rw [supply,Repeat.before,show trace _ _ _=_ from p,d,Field.cycle Echo.stable]

theorem rayFull (v : List Bool) (t j : Nat) :
    Rule30.run (row v) t (↑t-40+↑(length v.length)-↑j)=steps (supply v) (8+t) j := by
  have e := congrFun (RingScan.run_eq (steps (supply v) 8) t) j
  rw [RingScan.atTime,Cascade.frame,←steps_add] at e
  rw [row,view_run,HiddenTile.Fir.view,←e]
  congr 1
  omega

theorem ray (v : List Bool) (t j : Nat) :
    Rule30.run (row v) t (↑t-40-↑j)=steps (supply v) (8+t) (length v.length+j) := by
  rw [←rayFull]
  congr 1
  omega

theorem ready (v : List Bool) :
    Echo.At (Rule30.run (row v) 4) 36 (14*(1+9*v.length+v.count false)) := by
  obtain ⟨_,f,d⟩ := pop v
  have r : 4*(14*(1+9*v.length+v.count false))=56*units v := by unfold units;omega
  refine ⟨by decide,?_,?_⟩
  · rw [r]
    intro t l
    obtain ⟨j,q⟩ := Nat.exists_eq_add_of_le (show 2≤length v.length by unfold length;omega)
    rw [Nat.add_comm] at q
    have p := Toggle.sample f l
    rw [q,Growth.decode,←steps_add] at p
    rw [Toggle.trit,Ruler.frame,Ruler.frame,←Rule30.run_add,←p,
      show (12+t)=8+(4+t) by omega,←rayFull,←rayFull]
    congr 2 <;> omega
  · funext j
    rw [drop,western,show (-↑(36+j:Nat):Int)=↑(4:Nat)-40-↑j by omega,ray]
    exact congrFun d j

theorem westBits (v : List Bool) (j : Nat) : row v (-40-↑j)=image Echo.stock j := by
  have e := picture (pop v).1 (show drop (supply v) (length v.length)=Echo.stock from
    (incoming v Echo.stock).2)
  simpa only [Rule30.run,Int.natCast_zero,Int.zero_sub] using
    (ray v 0 j).trans (congrFun e j)

theorem west (v : List Bool) (p : Int) (l : p≤ -40) : row v p=row [] p := by
  obtain ⟨j,h⟩ : ∃j:Nat,p= -40-↑j := ⟨(-40-p).toNat,by omega⟩
  rw [h,westBits,westBits]

theorem east (v : List Bool) (p : Int) (l : 1018+9476*↑v.length<p) :
    row v p=false := RingScan.blank _ _ (by unfold length;omega)

theorem warmup (v : List Bool) (t : Nat) (l : t<12) :
    drop (steps (supply v) (12+t)) (length v.length)=
    drop (steps (supply v) t) (length v.length) := by
  obtain ⟨q,f,d⟩ := pop v
  have y := (Live.split f).1
  rw [Fifteen.At,stack,Field.train_size] at y
  have u : trace (steps (supply v) 12) (length v.length) 12=Toggle.strip 12 := q
  have z : trace (steps (steps (supply v) 12) (12*(56*units v))) (length v.length)
      (12*(56*units v))=Toggle.strip (12*(56*units v)) := by rw [Toggle.multiple]; exact y
  rw [steps_add,Repeat.before,Toggle.early z (by unfold units;omega),d,
    Repeat.before,Toggle.early u (by omega)]
  exact congrArg _ (incoming v Echo.stock).2.symm

theorem early (v : List Bool) (t : Nat) (l : t<4) :
    Rule30.run (row v) (t+12) (-785)=Rule30.run (row v) t (-797) := by
  rw [show (-785:Int)=↑(t+12:Nat)-40-↑(757+t:Nat) by omega,
      show (-797:Int)=↑t-40-↑(757+t:Nat) by omega,ray,ray,
      show 8+(t+12)=12+(8+t) by omega]
  exact congrFun (warmup v (8+t) (by omega)) (757+t)

end Measure
end Rule30.Selector.Weighted
