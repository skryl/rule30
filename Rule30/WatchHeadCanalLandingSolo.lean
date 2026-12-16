import Rule30.WatchHeadCanalLandingBoard

/-! Universal table, tape and address. All occupancy taps through
the selected rank are preserved on a single finite installation. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Landing
open Compass.Pulse (Word)

variable (p : CTS.Program) (w : Word) (k n : Nat)

def occupancy :=
  machine p w (Solo.offset (base p) (k+1)) (3*k+2) (Unison.elapsed p w k) n

theorem contacts {i : Nat} (l : i≤k) :
    let c := occupancy p w k n
    c.row (Unison.elapsed p w i) (c.tap (3*i+2))=false ↔ Unison.tapeAt p w i=[] := by
  dsimp only
  rw [occupancy,atRank _ _ _ _ _ _ (by omega),Unison.absolute]
  exact Solo.contains (Solo.finite (base p) (k+1))
    (Solo.tuned _ (show i<k+1 by omega)) _

theorem verdict :
    Solo.Gate.heard (occupancy p w k n).x ↔ Unison.tapeAt p w k=[] :=
  (relay ..).trans (contacts p w k n (Nat.le_refl k))

theorem noMove :
    let c := occupancy p w k n
    Solo.Gate.heard c.x ↔ ¬∃r,c.RawMove (Fast.shape p) (c.row (Unison.elapsed p w k)) r := by
  dsimp only
  rw [verdict,occupancy,(status _ _ _ _ _ _ (k:=k) rfl).2,Classical.not_not]

theorem later {i : Nat} (e : Unison.tapeAt p w i=[]) :
    Solo.Gate.heard (occupancy p w (i+k) n).x :=
  (verdict ..).mpr (Unison.recurrent p w e k).1

theorem finite :
    let c := occupancy p w k n
    let d := Unison.elapsed p w k
    c.Loaded p ∧
    (∀x<Solo.Gate.bound (ticks p d) n,c.x x=Quick.Seven.Library.Steer.wall 0 x) ∧
    ∀x≥right p (3*k+2) d n,c.x x=false :=
  ⟨header ..,borders ..⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Landing
