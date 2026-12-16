import Rule30.CouplerChorusColumn
import Rule30.DoubleRelayBobbinTrackShape

/-! An active Flare pin with an immediate eastern high cannot
occur at any later tick of this relay. The western phase and
the first eight sites ahead of the packet identify the pin's
only candidate time class. At a positive return its neighbor
is forced low. -/
namespace Rule30.Coupler.Seal
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass hiding bit
open Queue (launch)
open Queue.Fast (Clock)
open Queue.Flare (Base bit)
open QueueVeto.FuseLine (live pulse First)
open Return (prog)
open Beacon (Fires)
open Current (yard setup encode clock epoch boot offset)
open QueueVeto.FuseLine (path front ribbon)
open Queue.Flare (center phase same)
open Queue.Flare.Mill (slide slideRun)
open Center.Reverse (word short)
open Ruler (frame)
set_option maxHeartbeats 410000
set_option maxRecDepth 6200
set_option Elab.async false

def Initial (x : Row) (s : Int) := live x s ∧ x (s+1)=true

variable {x : Row} {s z : Int} {t : Nat}

private theorem extendsLeft {p : Int} (a : Base x s p) (b : live x z) (i : Int) :
    bit (p+(i-s))=bit (66+(i-z)) := by
  let j := (i-min s z)%143+min s z-143
  rw [same (i:=p+(i-s)) (j:=p+(j-s)) (by unfold j;omega),
    same (i:=66+(i-z)) (j:=66+(j-z)) (by unfold j;omega),
    ←a _ (by unfold j;omega),←b.1 _ (by unfold j;omega)]

set_option maxHeartbeats 2000000 in
private theorem mark : ∀j : Fin 26,∀w : Fin 32,(ribbon j.val).testBit w.val=true →
    ¬∀i : Fin 5,w.val.testBit i.val=bit (phase (19+j.val)+↑i.val) := by decide +kernel

set_option maxHeartbeats 2000000 in
private theorem identify : ∀j : Fin 26,∀d : Fin 5,
    (∀i : Fin 8,bit (phase (19+j.val)-1-↑i.val)=bit (66-↑d.val-1-↑i.val)) →
      j.val=0 ∧ d.val=2 := by decide +kernel

theorem locate (h : live x s) (a : live (run x t) z) :
    t%26=0 ∧ z=front s t+2 := by
  let f := front s t
  have p : Base (run x t) f (phase (19+t%26)) :=
    (path h t).1.phase (by rw [Queue.Flare.modulo,Queue.Flare.modulo (19+t%26),
      show (19+t)%26=(19+t%26)%26 by omega])
  have g := extendsLeft p a
  have lo : f≤z := by
    apply Int.le_of_not_gt
    intro v
    have q := p z v
    rw [g,Int.sub_self,Int.add_zero,a.2] at q
    exact (by decide : false≠bit 66) q
  have hi : z<f+5 := by
    apply Int.lt_of_not_ge
    intro v
    have e := mark ⟨t%26,by omega⟩ ⟨word (run x t) f 5,short ..⟩ (path h t).2
    apply e
    intro i
    dsimp only
    rw [Center.word_bit _ _ (by omega),a.1 _ (by omega),←g]
    apply congrArg bit;omega
  have q := identify ⟨t%26,by omega⟩ ⟨(z-f).toNat,by omega⟩
  have e := q (by
    intro i
    dsimp only
    have y := g (f-1-↑i.val)
    rw [show phase (19+t%26)+(f-1-↑i.val-f)=phase (19+t%26)-1-↑i.val by omega,
      show 66+(f-1-↑i.val-z)=66-↑(z-f).toNat-1-↑i.val by omega] at y
    exact y)
  dsimp only at e
  exact ⟨e.1,by change z=f+2;omega⟩

theorem only (h : live x s) (a : Initial (run x t) z) : t=0 ∧ z=s := by
  obtain ⟨l,g⟩ := locate h a.1
  cases t with
  | zero => exact ⟨rfl,by unfold front center at g;omega⟩
  | succ t =>
    have y := (path h t).2
    rw [show t%26=25 by omega] at y
    let f := front s t
    have b : ∀i : Fin 32,(ribbon 25).testBit i.val=true →
        i.val.testBit 2=true ∧ i.val.testBit 3=true := by decide +kernel
    have r := b ⟨word (run x t) f 5,short ..⟩ y
    dsimp only at r
    rw [Center.word_bit _ _ (show 2<5 by decide),Center.word_bit _ _ (show 3<5 by decide),
      show f+↑(2:Nat)=z+1-1 by unfold f front center;unfold front center at g;omega,
      show f+↑(3:Nat)=z+1 by unfold f front center;unfold front center at g;omega] at r
    have c := a.2
    rw [run,Rule30.step,r.1,r.2,localRule,Bool.true_or] at c
    contradiction

end Rule30.Coupler.Seal
