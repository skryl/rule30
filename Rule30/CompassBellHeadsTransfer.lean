import Rule30.CompassBellHeadsPace

/-!
Three heads are sufficient for a write. Dock sends the spare up
to the auxiliary head. The main advances in a fixed finite cycle
on the steps of the auxiliary while the spare stays fixed. Align
brings the spare up to the new main. The equality of their final
positions is a conclusion, never a test made by the heads.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Heads
open HeadPilot (q live)
open Plan (Target)
open Pulse (Word)
open Duet (Slot slot delayed width Cadence)

variable {p : Target} {s m : Nat}

def Transfer (a : Slot p) (z : Nat) (fresh b : Bool) (x r e y r' f : Row) :=
  ∃ h, Dock e r h ∧ ∃ t, measure h e t ∧ Cadence (width z) (a.speed z fresh b) t x y ∧
    f=q.after e t ∧ Align y f h r'

theorem transferred (p : Target) (z k : Nat) (a : 0<k) (fresh b : Bool)
    (g : s≤edge z k) (lo : 0<m) (hi : m≤edge z k) (y r' f : Row) :
    Transfer (slot p k) z fresh b (live s) (live m) (Duet.signal z k) y r' f ↔
      y=live (s+gain p z k fresh [b]) ∧ f=Duet.signal z (k+1) ∧ r'=y := by
  have time : edge z k*63=unit (k-1)*width z := Duet.period _ _ a
  have tail : q.after (Duet.signal z k) (edge z k*63)=Duet.signal z (k+1) :=
    Duet.moved ..
  have step : Cadence (width z) ((slot p k).speed z fresh b) (edge z k*63) (live s) y ↔
      y=live (s+gain p z k fresh [b]) := by
    rw [time,Cadence.exact (Duet.wide z),Ring.advance,Duet.speed _ _ _ a]
  simp only [Transfer,docked lo hi,exists_eq_left,measured,step,tail]
  apply and_congr_right
  rintro rfl
  apply and_congr_right
  rintro rfl
  have h := rates p z k a fresh b
  have up := increase z k
  exact aligned (s:=edge z k) (v:=edge z (k+1)) (by omega : edge z k≤s+gain p z k fresh [b]) (by omega) (power z (k+1))

theorem release (p : Target) (z j : Nat) (a : 0<j) (w : Word) (b : Bool)
    (r y r' f : Row) (spare : r=delayed p z j w ∨ r=Duet.signal z (j+w.length)) :
    Transfer (slot p (j+w.length)) z w.isEmpty b (delayed p z j w) r
      (Duet.signal z (j+w.length)) y r' f ↔
      y=delayed p z j (w++[b]) ∧ f=Duet.signal z (j+w.length+1) ∧ r'=y := by
  have e := Duet.raised p z j w b
  rw [delayed,Ring.advance] at e
  rw [←e]
  have small := bound p z j w
  rcases spare with h|h <;> rw [h]
  · exact transferred p z _ (by omega) _ _ small
      (Nat.add_pos_right _ (positive j)) small y r' f
  exact transferred p z _ (by omega) _ _ small (nonzero z (j+w.length)) (Nat.le_refl _) y r' f

end Rule30.Rotor.Front.Pair.Compass.Bell.Heads
