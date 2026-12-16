import Rule30.PentaFoldFan

/-! On the sender, every incoming positive pin replaces a natural
zero. OR suffices for all assignments. -/
namespace Rule30.Penta.Slant.Difference.Input.Fold
open Tern (Label Covers ticks)
open Counter (Program)
set_option Elab.async false
set_option maxRecDepth 4096

theorem emptySeed : Cord.Ready (Cord.seed [] []) 0 := Cord.mounted [] []

theorem baseLow (a : Bits) (m : Nat) :
    Lab.base (Cord.seed [] []) a m (-1)=false := by
  have d : ∃s,Cord.Ready (Lab.base (Cord.seed [] []) a m) s := by
    induction m with
    | zero => exact ⟨_,emptySeed⟩
    | succ k ih =>
      obtain ⟨s,b⟩ := ih
      exact ⟨_,Cord.normal b (a k)⟩
  obtain ⟨s,b⟩ := d
  exact (Cord.zero b).command

theorem low (a : Bits) (m t : Nat) (e : t+1=39*m) :
    step (Lab.field (Cord.seed [] []) a t) (Lab.site m)=false := by
  cases m with
  | zero => omega
  | succ m =>
    have z := baseLow a (m+1)
    rw [Lab.base,Cord.step,Cord.second,Cord.first,←run_add] at z
    rw [show t=39*m+38 by omega,Lab.through _ _ _ _ (by decide),
      show Lab.site (m+1)+18*↑m= -1-18 by unfold Lab.site;omega]
    exact z

variable {Q : Type} [DecidableEq Q] (p : Program Q) (S : List (Label Q)) (s : Two.Config Q)

theorem equals :
    ideal p S s=Lab.field (Cord.seed [] []) (Lab.controls p S (Tern.play p S s)) := by
  rw [ideal,Lab.clocked,(Tern.actual _ _ _).row]

theorem emptyFirst :
    Lab.controls p S (Tern.play p S s) 0=false := by
  have b := controlAt p S s 0 0 (by have := large p S;omega)
  rw [Nat.mul_zero,Nat.add_zero,value,show channel p S 0=none by rfl] at b
  exact b

theorem seed : ideal p S s 0=Cord.seed [] [] := by
  funext i
  rw [equals,show 0=39*0+0 by rfl,Lab.view _ _ _ _ (by decide),run,Lab.rack,
    Lab.base,emptyFirst,Tern.low emptySeed]
  simp

theorem contact (m : Nat) :
    ideal p S s (39*m) (Lab.site m)=
      value p S s (m/ticks p S) (m%ticks p S) := by
  have pos : 0<ticks p S := by have := large p S;omega
  have e := controlAt p S s (m/ticks p S) (m%ticks p S) (Nat.mod_lt _ pos)
  rw [Nat.div_add_mod] at e
  rw [equals,Lab.assigned,e]

theorem noInput (m t : Nat) (e : t+1=39*m) :
    step (ideal p S s t) (Lab.site m)=false := by
  rw [equals];exact low _ _ _ e

end Rule30.Penta.Slant.Difference.Input.Fold
