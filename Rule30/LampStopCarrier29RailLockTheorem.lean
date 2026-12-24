import Rule30.LampStopCarrier29RailLockWindow
import Rule30.LampStopCarrier29RailLockCheck8

/-! The 884-ray threshold and uniqueness with the verification discharged. -/
namespace Rule30.LampStop.Carrier29.RailLock
set_option Elab.async false

open Ruler (frame)

variable {x y : Row} {i j : Int} {w m : Nat}

/-- No return to two identical half-periods, even at the very last port. -/
theorem Window.noHalf (q : Window x i) (e : Reset x i w) : ¬Half x (i-↑w) := by
  have r := q.lift e
  obtain ⟨_,u⟩ := (copySeen _ _).endPort r
  intro h
  apply noReturn Checked.certificate (copySeen _ _) r
  apply u.short
  intro t l
  rw [←q.edges w (t+29) (by omega),←q.edges w t (by omega),h t l]

/-- The first 293 initial bits are fixed as soon as 884 rays return. -/
theorem Window.forced (q : Window x i) (e : Reset x i w) (l : 884≤w) :
    Word x i 293 rail := by
  have f := RailLock.forced Checked.certificate (copySeen _ _) (q.lift e) l
  intro k h
  rw [←copied x i k,f.1 _ h]

/-- A different 293-bit prefix is possible for exactly the shorter tests. -/
theorem threshold (w : Nat) :
    (∃x : Row,Window x 0 ∧ Reset x 0 w ∧ ¬Word x 0 293 rail) ↔ w≤883 := by
  constructor
  · rintro ⟨x,q,e,d⟩
    exact Nat.le_of_not_lt fun l => d (q.forced e l)
  intro l
  exact ⟨Wave.patch,Wave.gateInput.window,fun j h => Wave.returned.reset j (by omega),Wave.different⟩

/-- Entirely finite tests can also force live values inside an arbitrarily long strip. -/
theorem Window.interior (p : Window x i) (q : Window y j) (a : Reset x i w)
    (b : Reset y j w) (l : m+883≤w) (t : Nat) (h : t<58) :
    frame x t (i-↑m)=frame y t (j-↑m) := by
  exact (congrArg Prod.fst (p.edges m t h)).trans
    ((agree Checked.certificate (copySeen x i) (copySeen y j) (p.lift a) (q.lift b) l t).trans
      (congrArg Prod.fst (q.edges m t h)).symm)

/-- For a permanent input, the infinite continuation is the periodic one. -/
theorem uniqueWest (p : Seen x i first) (q : ∀w,Reset x i w) (m t : Nat) :
    frame x t (i-↑m)=frame Wave.row t (0-↑m) := by
  exact agree Checked.certificate p Wave.realized (p.full (q (m+883)))
    (fun _ _ => Wave.temporal _) (Nat.le_refl _) t

end Rule30.LampStop.Carrier29.RailLock
