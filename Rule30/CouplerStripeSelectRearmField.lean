import Rule30.CouplerStripeSelectCodeHistory

/-! A terminal receiver with two settings. In both settings
the west is periodic with period 36. The two exteriors differ
only by a translation of two cells. -/
namespace Rule30.WriteChain.Select.Rearm
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right advance west)
open Carrier (ray Agree)

def base (f : Bool) : Nat := if f then 0x8d95c5a9e else 0x365716a7a

def patch (f : Bool) : Nat :=
  if f then 0x7a482099a8b4d86f8ff2381b419f995c
  else 0x7a5da76f2c9752077a365716a7a36571

def ground (f : Bool) : Row := fun j => (base f).testBit (j%36).toNat

def wall (f : Bool) : Row := fun j =>
  if j< -128 then ground f j else (patch f).testBit (j+128).toNat

theorem same (f : Bool) (i j : Int) (h : i%36=j%36) : ground f i=ground f j := by
  rw [ground,ground,h]

theorem translated (j : Int) : ground false j=ground true (j-2) := by
  have h (i : Fin 36) :
      ground false i.val=ground true (↑i.val-2) := by decide +revert +kernel
  let i : Fin 36 := ⟨(j%36).toNat,by omega⟩
  rw [same false j i.val (by dsimp only [i];omega),h i]
  exact same true _ _ (by dsimp only [i];omega)

theorem one (f : Bool) (j : Int) : right (ground f) 1 j=ground f (j+14) := by
  have h (b : Bool) (i : Fin 36) :
      right (ground b) 1 i.val=ground b (↑i.val+14) := by decide +revert +kernel
  let i : Fin 36 := ⟨(j%36).toNat,by omega⟩
  have v := h f i
  rw [show 1=0+1 by decide,advance,Switch.Register.start] at v
  rw [show 1=0+1 by decide,advance,Switch.Register.start,
    same f j i.val (by dsimp only [i];omega),
    same f (j+1) (↑i.val+1) (by dsimp only [i];omega),
    same f (j+2) (↑i.val+2) (by dsimp only [i];omega),
    same f (j+14) (↑i.val+14) (by dsimp only [i];omega)]
  exact v

theorem motion (f : Bool) (t : Nat) (j : Int) :
    right (ground f) t j=ground f (j+14*↑t) := by
  induction t generalizing j with
  | zero => simp
  | succ t ih =>
    have h := one f (j+14*↑t)
    rw [show 1=0+1 by decide,advance,Switch.Register.start] at h
    rw [advance,ih,ih,ih,show j+1+14*↑t=j+14*↑t+1 by omega,
      show j+2+14*↑t=j+14*↑t+2 by omega,h]
    congr 1
    omega

theorem back (f : Bool) (j : Int) : ray (ground f) 6 j=ground f j := by
  have h := west (ground f) 6 (j-12)
  rw [show j-12+2*↑(6:Nat)=j by omega,motion] at h
  rw [←h]
  exact same f _ _ (by omega)

theorem exterior (f : Bool) : Agree (-129) (wall f) (ground f) := by
  intro j l
  rw [wall,if_pos (by omega)]

end Rule30.WriteChain.Select.Rearm
