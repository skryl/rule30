import Rule30.SuccinctBalanceEast
import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerBalanceBit

/-! The table and operand are two independent compact inputs.
Every requested cell uses at most one of the two. The program
starts at slot 26 times the operand width so a physical search
selects the position given by the number of high operand bits. -/
namespace Rule30.Succinct.Charge
open LampStop.Carrier29.Rim.Adjust.Quarter.Duet.Bridge
open Rings.Pilot
open Route.Runner.Product
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 3500
attribute [local irreducible] Rule30.run

def plate (d : Bool) := Wall.supplyAt 0 (Balance.feed (fun _ => d) 0)
def west (v : Word) (j : Nat) := plate (v.bit (j/14666)) (j%425314)

def raw (v w : Word) (b : Bool) : Row := fun p =>
  if p≤ -2 then west v (-p-2).toNat else eastern w b (p+1).toNat

theorem exactRow (v w : Word) (b : Bool) :
    raw v w b=Balance.row v.bit w.expand b := by
  funext p
  rw [raw,Balance.row]
  split
  · exact (Balance.rawShort v.bit _).symm
  rw [Balance.length,Word.length,←eastAt,show (-1:Int)+↑(p+1).toNat=p by omega]
  rfl

theorem outside (v : Word) (j : Nat) (h : 14666*v.width≤j) :
    west v j=plate false (j%425314) := by
  rw [west,Word.outside _ _ (by omega)]

theorem fixed (v w : Word) (b : Bool) :
    (∀p : Int,p≤ -2-↑(14666*v.width:Nat) →
      raw v w b p=plate false ((-p-2).toNat%425314) ∧
      raw v w b (p-425314)=raw v w b p) ∧
    ∀p : Int,19+↑(size w)≤p → raw v w b p=Wall.eastern 0 p := by
  constructor
  · intro p l
    rw [raw,raw,if_pos (by omega),if_pos (by omega),outside _ _ (by omega),
      outside _ _ (by omega),show (-(p-425314)-2).toNat%425314=(-p-2).toNat%425314 by omega]
    exact ⟨rfl,rfl⟩
  intro p l
  rw [exactRow]
  exact Balance.east _ _ _ _ (by rw [Balance.length,Word.length];exact l)

def pad (v w : Word) := Word.join (.zeros (26*w.width)) v
def load (v w : Word) := raw (pad v w) w

theorem index (v w : Word) :
    (pad v w).bit (Balance.count w.expand)=v.bit (w.expand.count true) := by
  simp only [pad,Word.bit,Word.lookup,Word.zeros,Word.width,List.length_cons,List.length_nil,
    Nat.zero_add,Nat.mul_one,Balance.count,Word.length,if_neg (by omega : ¬26*w.width+w.expand.count true<26*w.width),
    Nat.add_sub_cancel_left]

theorem first (v w : Word) (b : Bool) (t : Nat) :
    Tile.first (load v w b) t ↔ b=true ∧ t=Balance.whenZero w.expand := by
  rw [load,exactRow,Balance.exactly]

theorem silent (v w : Word) (t : Nat) : ¬Tile.fires (run (load v w false) t) := by
  rw [load,exactRow]
  exact Balance.blank _ _ _

theorem selected {v w : Word} {b : Bool} {t : Nat} (h : Tile.first (load v w b) t) :
    let x := load v w b
    run x (t+3310) (-1556)=v.bit (w.expand.count true) ∧
    run x (t+5390) (-2412)=(!run x (t+3310) (-1556)) ∧
    run x (t+8700) (-3499)=(!run x (t+3310) (-1556)) := by
  rw [load,exactRow] at h ⊢
  have a := Balance.select h
  exact ⟨a.2.1.trans (index v w),a.2.2.2.1,a.2.2.2.2.1⟩

end Rule30.Succinct.Charge
