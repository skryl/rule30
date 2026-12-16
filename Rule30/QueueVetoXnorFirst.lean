import Rule30.QueueVetoXnorLive

/-! The first three sweeps select the two literal bits, 2,328
sites apart. The relative placement after selection depends on
whether the first bit caused an emission. -/
namespace Rule30.QueueVeto.Xnor
open Rule30.DoubleRelay.Bobbin
open Rule30.DoubleRelay.Bobbin.Track
open HiddenTile.Ivy.Fifo (Word)
open TrackChime
open TrackChime.Vane (P length)
open Weave (Machine)
set_option Elab.async false
set_option maxRecDepth 3500
set_option maxHeartbeats 1600000

def twice (n : Nat) := Z 122 ++ P ++ Z 291 ++ P ++ Z (n-418)
def image (n : Nat) (a b : Bool) :=
  if a then (if b then twice n else layer n 121)
  else (if b then layer n 412 else Z (n-5))

theorem extract (m : Nat) (a b : Bool) :
    pick 8 4 (input m a b)=pairWord (span m-6) 121 412 a b := by
  have l := (long m).1
  have r := (count m).1
  apply List.ext_getElem?
  intro i
  rw [pick_at_of_pos (by decide),input,pair_at (by decide) (by omega),
    pair_at (by decide) (by omega)]
  simp only [show (8*i+4<total m) ↔ i<span m-6 by unfold total eight;omega,
    show (8*i+4=972) ↔ i=121 by omega,show (8*i+4=3300) ↔ i=412 by omega]

theorem first (m : Nat) (a b : Bool) :
    (Latch.machine P).state (false,input m a b) 3=(false,image (span m) a b) := by
  have l := (long m).1
  have p : (input m a b).length%2^(1+2)=2^1 := by
    rw [width,total,eight]
    change _%8=2;omega
  rw [Latch.selected P _ 1 p,Select]
  change (false,[false] ++ (pick 8 4 _).flatMap _) = _
  rw [extract,pairWord]
  have q (n : Nat) : (Z n).flatMap (emit (P++[false]))=Z n := emit_zeros _ _
  simp only [List.flatMap_append,q,List.flatMap_cons,Prod.mk.injEq,true_and]
  have z : 412-121-1=290 := rfl
  rw [z,show span m-6-412-1=span m-419 by omega]
  have h : [false]=Z 1 := rfl
  cases a <;> cases b <;>
    simp only [image,if_true,if_false,Bool.false_eq_true,emit,twice,layer,
      h, List.append_assoc]
  all_goals
    repeat' first | rw [←Z_add] | rw [←List.append_assoc (Z _) (Z _)]
  · apply congrArg Z;omega
  · rw [show 1+(span m-419)=span m-412-6 by omega]
  · rw [show 1+(290+(1+(span m-419)))=span m-121-6 by omega]
  · rw [show 1+(span m-419)=span m-418 by omega]

end Rule30.QueueVeto.Xnor
