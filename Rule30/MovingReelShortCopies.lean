import Rule30.MovingReelShortResult

/-! Every ten-sample fragment around a missing high also occurs in a quiet run. -/
namespace Rule30.MovingReel
namespace Retry
namespace Short
open ForwardLoom.Braid.Bell110Dock.Cert
open ForwardLoom.Braid.Bell110Dock.Cert renaming control → programRow
open Routing (Op)
open Routing.Op (LeftEq readied)
open Packet (Has agree evolve)
open CyclicScan HiddenTile HiddenTile.Holly.Home
open Two.Feedback.Control

def copy (j : Nat) := [940,961,960,959,1514,1856,996,524,1144,1143][j]!

theorem duplicate : ∀j : Fin 10,copy j.val<2000 ∧
    ∀i : Fin 10,Nine.beat 0 (486-j.val+i.val)=
      (if j.val=7 then early else seam).testBit (copy j.val+i.val) := by decide +kernel

def Same (x : Row) (t : Nat) (y : Row) (s : Nat) :=
  ∀i : Fin 10,run x (t+i.val) (-948)=run y (s+i.val) (-948)

variable {x y : Row} {a m t : Nat} {v w : Bool}

theorem endLine (h : Journey x a m v) (l : 102≤m) (t : Nat) (g : t<2150) :
    early.testBit t=run x (lead a m-1020+t) (-948) := by
  obtain ⟨b,z⟩ := take102 h.start l
  have f := coming z t g
  rwa [←run_add,←run_add,show a+(10*m-1020+t)=lead a m-1020+t by unfold lead;omega] at f

theorem firstStretch (h : Journey x a m v) (g : Journey y a m w)
    (l : 102≤m) (u : t<lead a m+1120) : Same x t y t := by
  intro i
  by_cases e : t+1020<lead a m
  · rw [h.tone _ (by omega),g.tone _ (by omega)]
  let r := t+i.val-(lead a m-1020)
  have z := (endLine h l r (by unfold r;omega)).symm.trans (endLine g l r (by unfold r;omega))
  rwa [show lead a m-1020+r=t+i.val by unfold r;omega] at z

theorem exception (h : Journey y a m w) (l : 102≤m) (e : m%2=0) (j : Fin 10) :
    ∃s,∀i : Fin 10,Nine.beat 0 (486-j.val+i.val)=run y (s+i.val) (-948) := by
  obtain ⟨p,b⟩ := duplicate j
  by_cases q : j.val=7
  · refine ⟨lead a m-1020+copy j.val,?_⟩
    intro i
    rw [b i,if_pos q,Nat.add_assoc]
    exact endLine h l _ (by omega)
  let u := lead a m+17
  refine ⟨u+11692+copy j.val,?_⟩
  intro i
  have z := listen ((h.operates e).each 0) (copy j.val+i.val) (by omega)
  rw [←run_add,show lead a m+17+speed*0+(11692+(copy j.val+i.val))=
    u+11692+copy j.val+i.val by unfold u;omega] at z
  rw [b i,if_neg q]
  exact z

theorem outside (p : Holly.Phase) {r : Nat} (h : ¬(p=0 ∧ r≤486 ∧ 486≤r+9)) (i : Fin 10) :
    Nine.beat p (r+i.val)=plain (r+i.val) := by
  rw [Nine.beat,if_neg (by intro a;exact h ⟨a.1,by omega,by omega⟩)]
  rfl

end Short
end Retry
end Rule30.MovingReel
