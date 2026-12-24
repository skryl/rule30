import Rule30.CouplerStripeSwitchTowerWake

/-! One literal bit suffices. The same fixed moving positions
also work with any sufficiently distant second input present. -/
namespace Rule30.WriteChain.Switch.Tower
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (Agree ray)
open Clock (Returns)
open Quartet (Engine reg setupTime)

def trigger := entries (pin 0) (fun _ => false)
def tap (m : Nat) := pos trigger 57 m

theorem pinOnly :
    trigger 0=false ∧ background 0=true ∧ ∀j : Int,j≠0 → trigger j=background j := by
  refine ⟨by decide,by decide,?_⟩
  intro j v
  by_cases f : j<0
  · rw [trigger,entries,if_pos f]
  by_cases e : j%980=0
  · rw [trigger,entries,if_neg f,if_pos e,pin,decide_eq_false (by omega),
      sameBase j 0 (by omega)]
    decide
  rw [trigger,entries,if_neg f,if_neg e]
  split
  · rw [sameBase j 15 (by omega)]
    decide
  rfl

theorem launched : Live trigger 57 := by
  have a : Empty (pin 0) (fun _ => false) 0 := by intro _ v;omega
  exact occupied a (Or.inl (by decide))

theorem one (m : Nat) (p : 0<m) :
    Engine trigger (ready trigger 57 m) (tap m) (span m) ∧
    tap m+10≤tap (m+1) ∧
    ∀u,settles trigger 57 m≤u → Writes trigger background (tap m) u (2*span m) :=
  ⟨launched.engine p,launched.wider p,fun _ => awake launched p⟩

variable {x y : Row} {i j : Int} {s t q : Nat}

theorem Mark.first (h : Mark x i s q) (g : Mark y j t q)
    (z : Agree i x y) : i=j := by
  let u := s+t
  rcases Int.lt_trichotomy i j with a|a|a
  · have f := h.flip u (by unfold u;omega)
    rw [z.after _ _ (Int.le_refl _),z.after _ _ (Int.le_refl _),
      g.prior.later (t:=u) (by unfold u;omega) i (by omega)] at f
    exact False.elim ((show ∀b : Bool,b≠(!b) by decide) _ f)
  · exact a
  have f := g.flip u (by unfold u;omega)
  rw [←z.after (u+q) j (by omega),←z.after u j (by omega),
    h.prior.later (t:=u) (by unfold u;omega) j (by omega)] at f
  exact False.elim ((show ∀b : Bool,b≠(!b) by decide) _ f)

theorem sameTap (m n : Nat) (d : tap m<offset n+15) :
    pos (compare 0 n) 57 m=tap m := by
  apply Eq.symm
  apply (launched.clock.atRank m).1.first ((near n).atRank m).1
  intro j a
  change j≤tap m at a
  by_cases f : j=0
  · subst j
    exact pinOnly.1.trans (single n).2.1.symm
  rw [pinOnly.2.2 j f,sparse 0 n j (by simpa [offset] using f) (by omega)]

end Rule30.WriteChain.Switch.Tower
