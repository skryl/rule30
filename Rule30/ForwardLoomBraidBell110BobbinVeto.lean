import Rule30.ForwardLoomBraidBell110BobbinMimic

namespace Rule30.ForwardLoom.Bobbin.Port
open Rule30.HiddenTile
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass.Queue
open Rule30.ForwardLoom.Braid.Bell110Dock
open Rule30.ForwardLoom.Braid.Bell110Dock.East
open Rule30.ForwardLoom.Braid.Bell110Dock.East.Link (Ladder.install)

/-- A positive decision has finite eastern reach. Arbitrarily many
western readings are allowed. -/
def Witnessed (p : Row → Prop) :=
  ∀x,p x → ∃b : Int,∀y : Row,(∀t : Nat,∀i : Int,i+↑t<b → run y t i=run x t i) → p y

theorem imitation (west : Row) (m : Nat) (t : Nat) (i : Int) (l : i+↑t<22+5*↑m) :
    run (row west (mimic m)) t i=run (row west []) t i := by
  apply light_cone
  intro j _ u
  exact alike _ _ _ (by omega)

theorem veto (west : Row) {p : Row → Prop} (g : Witnessed p) :
    ¬∀w,p (row west w) ↔ drains w := by
  intro h
  obtain ⟨b,v⟩ := g _ ((h []).mpr ⟨0,rfl⟩)
  apply survives b.toNat
  apply (h _).mp
  apply v
  intro t i u
  exact imitation _ _ _ _ (by omega)

theorem detector (west : Row) (d : Detector) :
    ¬∀w,d.eventually (row west w) ↔ drains w := by
  apply veto
  rintro x ⟨t,q⟩
  refine ⟨d.start+↑d.pattern.length+↑t,?_⟩
  intro y a
  refine ⟨t,?_⟩
  intro j
  rw [a _ _ (by omega)]
  exact q j

def window (r : Nat) (left : Int) (duration : Nat) (size : Nat) (x : Row) :=
  fun t : Fin duration => fun j : Fin size => run x (r+t.val) (left+↑j.val)

theorem windows (west : Row) (atTime : Nat → Nat) (site : Nat → Int)
    (duration size : Nat → Nat)
    (accept : ∀k, (Fin (duration k) → Fin (size k) → Bool) → Prop) :
    ¬∀w,(∃k,accept k (window (atTime k) (site k) (duration k) (size k) (row west w))) ↔
      drains w := by
  apply veto west (p:=fun x => ∃k,accept k (window (atTime k) (site k) (duration k) (size k) x))
  rintro x ⟨k,v⟩
  refine ⟨site k+↑(size k)+↑(atTime k)+↑(duration k),?_⟩
  intro y h
  have q : window (atTime k) (site k) (duration k) (size k) y=
      window (atTime k) (site k) (duration k) (size k) x := by
    funext t i
    exact h _ _ (by omega)
  exact ⟨k,q.symm ▸ v⟩

end Rule30.ForwardLoom.Bobbin.Port
