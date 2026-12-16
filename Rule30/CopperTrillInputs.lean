import Rule30.CopperTrillPass

/-! Three literal samples at independent tape coordinates. All other thinned-out cells are arbitrary. -/
namespace Rule30.Copper.Trill
open DoubleRelay.Bobbin
open MovingReel
open CyclicScan hiding first
open HiddenTile.Ivy.Fifo (Word)
open Carillon (Stream Token)
open Ruler (frame)
open Carillon.Token
open Coda (Layout Wheel spin trit runAt Schedule)


set_option Elab.async false

structure Input (h : Nat) (u : Pins) (w : Word) : Prop where
  width : w.length=2^h*21
  takes : Track.pick (2^h) 0 w=base u

def wire (h : Nat) (w : Word) (k : Nat) := w[2^h*k]?.getD false
def copies (h : Nat) (w : Word) : Pins := ⟨wire h w 10,wire h w 14,wire h w 18⟩
def initialPad (h : Nat) := 40*(2^h-1)*21
def begin (h : Nat) := initialPad h+1320

def spread (h : Nat) (u : Pins) (x : Stream) : Word :=
  List.ofFn fun i : Fin (2^h*21) =>
    if i.val%2^h=0 then (base u)[i.val/2^h]?.getD false else x i.val

theorem valid (h : Nat) (u : Pins) (x : Stream) : Input h u (spread h u x) := by
  have p := Nat.two_pow_pos h
  constructor
  · exact List.length_ofFn
  apply List.ext_getElem?
  intro i
  rw [Track.pick_at_of_pos p,Nat.add_zero,spread,List.getElem?_ofFn]
  by_cases v : i<21
  · rw [dif_pos (Nat.mul_lt_mul_of_pos_left v p),Nat.mul_mod_right,if_pos rfl,
      Nat.mul_div_cancel_left _ p,List.getElem?_eq_getElem (show i<(base u).length from v)]
    rfl
  rw [dif_neg (Nat.not_lt.mpr (Nat.mul_le_mul_left _ (Nat.le_of_not_gt v))),
    List.getElem?_eq_none (show (base u).length≤i from Nat.le_of_not_gt v)]

variable {h : Nat} {u : Pins} {w : Word}

theorem literal (a : Input h u w) : copies h w=u := by
  have f (k : Nat) : wire h w k=(base u)[k]?.getD false := by
    rw [wire,←a.takes,Track.pick_at_of_pos (Nat.two_pow_pos h),Nat.add_zero]
  rw [copies,f,f,f]
  rfl

theorem nonempty (a : Input h u w) : w≠[] :=
  List.length_pos_iff.mp (by rw [a.width];exact Nat.mul_pos (Nat.two_pow_pos _) (by decide))

theorem lower (a : Input h u w) :
    m.state (false,w) h=initial u ∧
    iterateSource CTS.next (Track.Latch.initial P w) (initialPad h)=Track.Latch.initial P (base u) :=
  by
    have z := Track.Latch.Silence.selected_at P w h 21 a.width
    rw [a.takes] at z
    exact z

end Rule30.Copper.Trill
