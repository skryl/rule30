import Rule30.SuccinctBalanceCheckLayout
import Rule30.SuccinctBalanceSeed

/-! Every cell of the nested-repetition body, including the independent panel and fixed firing header, equals its physical counterpart. -/
namespace Rule30.Succinct.Charge.Check.Compact
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5300

open LampStop.Carrier29.Rim.Adjust.Quarter.Duet.Bridge
open Rings.Pilot.Route.Runner.Product.Checker (form seed)
open WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return
open LampStop.Carrier29 (cells tip)

def input (v : Word) := spread v.expand
def extentOf (v : Word) := 715*(form (pad (input v))).length

theorem slotsSize (v : Word) : (slots v).width=extentOf v := by
  rw [←Word.length,layout,List.length_reverse,tapeSize]
  rfl

theorem bitAt (v : Word) (j : Nat) (l : j<extentOf v) :
    (slots v).bit j=cells (form (pad (input v))) 23 (extentOf v-1-j) := by
  rw [Word.in_range _ _ (by rwa [slotsSize])]
  simp only [layout,List.getElem_reverse,tapeAt,tapeSize]
  rfl

def left (p q a b e : Bool) :=
  List.ofFn (fun j : Fin 2053 => coupled [] (Selector.board p q a b e) true (-2054+↑j.val))
def right := List.ofFn (fun j : Fin 20 => tip true j.val)
def body (v : Word) (p q a b e : Bool) : Word :=
  .join (.lit (left p q a b e)) (.join (slots v) (.lit right))

theorem bodySize (v : Word) (p q a b e : Bool) :
    (body v p q a b e).width=2053+(extentOf v+20) := by
  rw [body,Word.width,Word.width,Word.width,Word.width,slotsSize,
    left,right,List.length_ofFn,List.length_ofFn]

theorem leftBit (v : Word) (p q a b e : Bool) (i : Nat) (l : i<2053) :
    (body v p q a b e).bit i=board (input v) p q a b e (-2054+↑i) := by
  rw [body,Word.bit,Word.lookup,if_pos (show i<(Word.lit (left p q a b e)).width by
    rw [Word.width,left,List.length_ofFn];exact l),Word.lookup,left,List.getElem?_ofFn,
    dif_pos l,Option.getD_some,board,coupled,coupled,
    Rings.Pilot.Route.Runner.Product.Checker.seed,Rings.Pilot.Route.Runner.Product.Checker.seed]
  simp only [if_pos (show (-2054:Int)+↑i≤ -2 by omega)]

theorem midBit (v : Word) (p q a b e : Bool) (j : Nat) (h : j<extentOf v) :
    (body v p q a b e).bit (2053+j)=board (input v) p q a b e (-1+↑j) := by
  have u : (body v p q a b e).bit (2053+j)=(slots v).bit j := by
    simp only [body,Word.bit,Word.lookup,Word.width,left,List.length_ofFn,
      if_neg (show ¬2053+j<2053 by omega),Nat.add_sub_cancel_left,slotsSize,if_pos h]
  rw [u,bitAt _ _ h,board,coupled,Rings.Pilot.Route.Runner.Product.Checker.seed,
    if_neg (by omega),if_neg (by omega),
    if_neg (by omega),LampStop.Carrier29.board,if_neg (by unfold extentOf at h;omega)]
  congr 1
  unfold extentOf at *
  omega

theorem lastBit (v : Word) (p q a b e : Bool) (j : Nat) (h : j<20) :
    (body v p q a b e).bit (2053+(extentOf v+j))=
      board (input v) p q a b e (-1+↑(extentOf v+j:Nat)) := by
  simp only [body,Word.bit,Word.lookup,Word.width,left,List.length_ofFn,
    if_neg (show ¬2053+(extentOf v+j)<2053 by omega),Nat.add_sub_cancel_left,slotsSize,
    if_neg (show ¬extentOf v+j<extentOf v by omega),right,List.getElem?_ofFn,
    dif_pos h,Option.getD_some]
  rw [board,coupled,Rings.Pilot.Route.Runner.Product.Checker.seed,
    if_neg (by omega),if_neg (by omega),
    if_neg (by omega),LampStop.Carrier29.board,if_pos (by unfold extentOf;omega)]
  congr 1
  unfold extentOf
  omega

end Rule30.Succinct.Charge.Check.Compact
