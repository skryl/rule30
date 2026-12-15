import Rule30.CompassBellApertureSevenShoalFrame
import Rule30.CompassBellApertureSevenShoalSentry

/-!
A one-token counterfactual at the actual post-write binary frame.
Both ordinary orbits in Contact.coupled are free of interventions.
-/
namespace Rule30.Watched.Control.Seven.Edge.Shoal.Contact
open Rotor.Front.Pair.Compass.Queue.Tower
open Tag (Bits)

set_option exponentiation.threshold 3200 in
theorem stale {v : Bits} {b : Bool} {h r : Nat → Nat}
    (p : Path v (Sentry.board b).x h r) :
    v.length<h 3136 ∧ 2^3090<h 3136 := by
  obtain ⟨t,l,u,a,_,c,_⟩ := tested p 103 (by decide)
  have z := Nat.lt_trans (p.order _ 3135 (by omega : t<3135)) (p.span 3135).2
  have e : 2^3090≤2^t := Nat.pow_le_pow_right (by decide) l
  exact ⟨Nat.lt_of_le_of_lt a z,Nat.lt_of_le_of_lt (Nat.le_trans e (Nat.le_trans
    (Nat.le_add_left _ _) c)) z⟩

theorem substitution :
    let v := tape true
    let s := run (Sentry.board true).x 3136
    ∃ h r,Path v (Sentry.board true).x h r ∧ Probes v h r ∧
      First v (r 25310) ∧ v.length<h 3136 ∧ 2^3090<h 3136 ∧
      readAt v (h 3136) 3180=false ∧ readAt v (h 17233) 29=true ∧
      reaches (states v (h 3136)).tape ∧
      ∃ w,change (states v (h 3136)).tape w ∧ snapshot w=shift (trial s 3180 true) ∧
        run (snapshot w) 14097 30=false ∧ ¬reaches w := by
  obtain ⟨h,r,p,q⟩ := (legal true).ready
  rw [←row true] at p q
  change Path (tape true) (Sentry.board true).x h r at p
  have u : Interior [] (word true) 3136 3180 := by
    have l : length []=0 := rfl
    have a : 44≤(word true).log2 := (Nat.le_log2 (by decide +kernel)).mpr (by decide +kernel)
    unfold Interior extent;omega
  obtain ⟨a,g⟩ := q 3136 3180 u
  obtain ⟨w,e,d,f⟩ := g (trial (run (Sentry.board true).x 3136) 3180 true) (Sentry.sender true) (by simp [trial])
    (fun j l => by simp [trial,l])
  have z := Sentry.sent true
  refine ⟨h,r,p,tested p,p.impulse Sentry.verdicts.1,(stale p).1,(stale p).2,?_,?_,
    a.mpr ((Sentry.remains true (by decide)).mpr rfl),w,e,d,?_,?_⟩
  · rw [p.exact];exact Sentry.sender true
  · rw [p.exact];exact Sentry.delivery true
  · rw [d,moved];exact z.1
  exact fun b => Bool.false_ne_true ((z.2.mp (f.mp b)).symm)

end Rule30.Watched.Control.Seven.Edge.Shoal.Contact
