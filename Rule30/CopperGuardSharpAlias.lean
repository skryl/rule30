import Rule30.CopperGuardSharpStation

/-! Two legal initial gates have identical eastern half-lines
starting just three cells west of the farther gate. -/
namespace Rule30.Copper.GuardSharp
open Rotor.Front.Pair.Compass.Queue.Flare
open Coupler.Wicket (Ready Low FirstLow Gate fire before)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 430000
open Coupler.Wicket (mask hold rearm)
open Center.Reverse (word short)
open Center (word_bit)
open GuardStamp (Until)

open GuardFar (Test Watches plant release)
variable {x : Row} {d n : Nat} {i a : Int}

def twin (a : Int) (x : Row) : Row := fun j =>
  if j<a then bit (2+(j-a)) else plant (a+17) x j

theorem legal (a : Int) (x : Row) : Ready (twin a x) a ∧ ¬Low (twin a x) a 0 := by
  have p : Base (twin a x) a 2 := fun j l => by rw [twin,if_pos l]
  have e : word (twin a x) a 4=10 := by
    have z := copy (x:=twin a x) (y:=bit) (a:=a) (b:=-15) 4 (by
      intro j l
      rw [twin,if_neg (by omega),plant,if_pos (by omega)]
      exact same (by omega))
    rw [z];decide +kernel
  have u := word_bit (twin a x) a (show 3<4 by decide)
  rw [e] at u
  exact ⟨Coupler.Wicket.ready p e,fun h => Bool.false_ne_true (h.symm.trans (u.symm.trans (by decide)))⟩

theorem joined (a : Int) (x : Row) : Rightmost (plant (a+17) x) (twin a x) (a-4) := by
  constructor
  · rw [twin,if_pos (by omega),plant,if_pos (by omega),
      show 2+(a-4-(a+17))=(-19:Int) by omega,show 2+(a-4-a)=(-2:Int) by omega]
    decide +kernel
  intro j l
  by_cases h : j<a
  · rw [twin,if_pos h,plant,if_pos (by omega)]
    have e : ∀k : Fin 3,bit (-18+↑k.val)=bit (-1+↑k.val) := by decide +kernel
    have u := e ⟨(j+3-a).toNat,by omega⟩
    dsimp only at u
    rw [show 2+(j-(a+17))=(-18:Int)+↑(j+3-a).toNat by omega,
      show 2+(j-a)=(-1:Int)+↑(j+3-a).toNat by omega,u]
  rw [twin,if_neg h]

theorem lower (f : Test) (o : Watches (i-1) f) (h : FixedDelay f i n d)
    (l : 20≤n) : n+3≤d := by
  apply Nat.le_of_not_gt
  intro v
  let a := i-↑n
  let z : Row := fun _ => false
  obtain ⟨r,u⟩ := release (a+17) z
  obtain ⟨p,e⟩ := legal a z
  have g : f (plant (a+17) z) d := by
    simpa using (h _ _ r (by unfold a;omega) (by unfold a;omega)).1 0 u
  have b : f (twin a z) d := by
    apply o _ _ g
    intro t q j w
    exact ((joined a z).after t).2 _ (by unfold a;omega)
  obtain ⟨k,t,m⟩ := (h _ _ p (by unfold a;omega) (by unfold a;omega)).2 d b
  rw [show k=0 by omega] at m
  exact e m

end Rule30.Copper.GuardSharp
