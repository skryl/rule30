import Rule30.CouplerWicketListen
/-! A literal ten-cell mark for a waiting or releasing Wicket.
The last nine cells already occur in the Flare background. -/
namespace Rule30.Copper.GuardStamp
open Rotor.Front.Pair.Compass.Queue.Flare
open Coupler.Wicket (Ready Low FirstLow Gate fire before)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 430000

variable {x : Row} {a i : Int} {t : Nat}

def glyph (j : Nat) := if j=0 then false else bit (2-↑j)

def Stamp (x : Row) (i : Int) := ∀j : Fin 10, x (i-↑j.val)=glyph j.val

private theorem absent : ∀p : Fin 143, ¬∀j : Fin 10, bit (↑p.val-↑j.val)=glyph j.val := by
  decide +kernel

theorem minimal : ∀j : Fin 9, bit (90-↑j.val)=glyph j.val := by decide +kernel

theorem portrait : ∀j : Fin 10, glyph j.val=Nat.testBit 70 j.val := by decide +kernel

theorem outside (g : Base x a i) {b : Int} (e : b<a) : ¬Stamp x b := by
  let p : Fin 143 := ⟨((i+(b-a))%143).toNat,by omega⟩
  intro h
  apply absent p
  intro j
  rw [←h j,g _ (by omega)]
  have : (p.val:Int)=(i+(b-a))%143 := by unfold p;simp;omega
  apply same;omega

theorem initial (g : Gate x a) {b : Int} (l : b≤a) : Stamp x b ↔ b=a := by
  constructor
  · intro h
    exact Int.le_antisymm l (Int.le_of_not_gt (fun r => outside g.1 r h))
  rintro rfl j
  by_cases z : j.val=0
  · have p := (Coupler.Wicket.spot g).2
    rw [glyph,if_pos z,z,Int.natCast_zero,Int.sub_zero]
    rw [Int.sub_add_cancel] at p
    exact Bool.eq_false_iff.mpr (by change x b ≠ bit 2; exact p)
  rw [glyph,if_neg z,g.1 _ (by omega)]
  exact same (by omega)

end Rule30.Copper.GuardStamp
