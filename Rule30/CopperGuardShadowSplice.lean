import Rule30.CopperGuardShadowFault

/-!
Any single replacement of any number of eastern sites at any
physical time leaves the future Chime verdict unchanged, provided
the replacement respects the nine-site interface.
-/
namespace Rule30.Copper.GuardShadow
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Fast (Clock raw)
open Queue.Binary (age body)
open Queue.Flare (Base gate terminal Socket same inspect)
open Queue.Flare.Mill (slide slideRun)
open CTS (Program)
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false
open Queue.Flare.Focus.Path (state live)
open Queue.Binary (elapsed Loaded Move parse)
open Queue.Flare.Focus (train)
open DoubleRelay.Bobbin
open GuardChime
open GuardPrompt (site ray basis)

variable (p : Program) (a r : Nat)

def offset := (↑(distance p a):Int)-↑(distance p r)
def Kept (u : Nat) (z : Row) :=
  ∀i,i+offset p a r≤14 → z i=run (install p a r) u i

theorem preserved {u : Nat} {z : Row} (h : Kept p a r u z) :
    Wall (slide z (-offset p a r)) (distance p a+u) := by
  obtain ⟨g,b⟩ := clean p
  have d : Wall (run (stock p) (distance p a+u)) (distance p a+u) := g.protected b _
  apply d.edit
  intro i l
  rw [slide,h _ (by omega),window]
  congr 1
  unfold offset
  omega

theorem negative {u : Nat} {z : Row} (h : Kept p a r u z) (g : a≤r) (n : Nat) :
    ¬heard z n := by
  have b : distance p a≤distance p r := Nat.mul_le_mul_left _ g
  have e := (preserved p a r h).silent (offset p a r) (by unfold offset;omega) n
  rwa [inverse] at e

theorem positive {u : Nat} {z : Row} (h : Kept p a r u z) (g : r<a) (v : Nat) :
    ∃j, v≤j ∧ j≤v+distance p (a-r)+width+10 ∧ heard z j := by
  have k : distance p (a-r)+distance p r=distance p a := by
    rw [distance,distance,distance,←Nat.mul_add,Nat.sub_add_cancel (by omega)]
  have m := Nat.le_trans (large p)
    (Nat.le_mul_of_pos_right (scale p) (by omega : 0<a-r))
  change width≤distance p (a-r) at m
  have e := (preserved p a r h).repeated (offset p a r) (by unfold offset;omega) v
  rwa [inverse,show (offset p a r).toNat=distance p (a-r) by unfold offset;omega] at e

theorem reports {u : Nat} {z : Row} (h : Kept p a r u z) (v : Nat) :
    Reports z v ↔ r<a := by
  constructor
  · rintro ⟨t,_,e⟩
    exact Nat.lt_of_not_ge (fun l => negative _ _ _ h l t e)
  intro e
  obtain ⟨j,l,_,b⟩ := positive _ _ _ h e v
  exact ⟨j,l,b⟩

theorem within {u : Nat} {z : Row} (h : Kept p a r u z) (v w : Nat)
    (g : v+scale p*(a+2)≤w) :
    GuardPrompt.Contact z v w ↔ r<a := by
  constructor
  · rintro ⟨t,_,_,e⟩
    exact (reports _ _ _ h 0).mp ⟨_,Nat.zero_le _,(crop _ _).mp e⟩
  intro e
  obtain ⟨j,l,b,f⟩ := positive _ _ _ h e v
  refine ⟨j,l,?_,(crop _ _).mpr f⟩
  have m := Nat.mul_le_mul_left (scale p) (Nat.sub_le a r)
  have s := large p
  rw [Nat.mul_add] at g
  rw [distance] at b
  unfold width at *
  omega

end Rule30.Copper.GuardShadow
