import Rule30.SelectorContact
import Rule30.SelectorProjection
import Rule30.GridRevisitPhaseInfluence
import Rule30.LampStopBorrowDockWest

/-!
A fixed all-time detector for arbitrary lookup. The two periodic
exteriors, observation sites and detected word are independent
of every input, table and arity. The only possible hit time
depends on the arity. This is a finite computation.
-/
namespace Rule30.Selector
open Grid.Revisit.PhaseCounter
open HiddenTile.Register (detector)
open HiddenTile.Restart (Past)
open HiddenTile
variable {k : Nat}

def station (k : Nat) := Dock.port (time k)
def date (k : Nat) := Dock.date (time k)
def alarm (f : Table k) (z : Address k) :=
  install f z true (station k) (Dock.terminal (time k))

theorem fired (f : Table k) (z : Address k) (t : Nat) :
    detector.fires (run (alarm f z) t) ↔ t=date k ∧ f z=true := by
  obtain ⟨h,a⟩ := contact f z true (station k) (Dock.terminal (time k))
  change run (alarm f z) (time k) (station k)=(f z ^^ true) at h
  have b : ∀i,i<Dock.port (time k) →
      run (alarm f z) (time k-0) i=Dock.terminal (time k) i := a
  rw [Sentry.reached (k:=0) (Nat.zero_le _) b,←show station k=Dock.port (time k) from rfl,
    Nat.sub_zero,h]
  simp [date]

theorem eventually (f : Table k) (z : Address k) :
    (∃t,detector.fires (run (alarm f z) t)) ↔ f z=true := by simp [fired]

def cutoff (k : Nat) :=
  min (station k) (HiddenTile.Restart.base (Turn.extent (Dock.size (time k)) 78)) - 4*↑(time k)
def limit (k : Nat) := -origin k (station k)

theorem exterior (f : Table k) (z : Address k) :
    Past (alarm f z) (cutoff k) ∧ ∀i,limit k<i → alarm f z i=false := by
  constructor
  · unfold cutoff
    apply LampStop.Borrow.Landing.backwards
    intro i hi
    have a := (contact f z true (station k) (Dock.terminal (time k))).2
    exact (a i (by omega)).trans
      (Turn.west (Dock.size (time k)) [Dock.invert] i (by change i<HiddenTile.Restart.base (Turn.extent (Dock.size (time k)) 78);omega))
  intro i hi
  unfold limit at hi
  rw [alarm,install,HiddenTile.Fir.view,RingScan.row,if_pos (by omega)]

theorem positive (k : Nat) (i : Int) :
    (∃b,∀ (f : Table k) z,alarm f z i=b) ∨
    (∃a,∀ (f : Table k) z,alarm f z i=f a) ∨
    (∃q,∀ (f : Table k) z,alarm f z i=z q) := by
  let r := origin k (station k)+i
  let s := adapter true (west (station k) (Dock.terminal (time k)))
  by_cases h : 0<r
  · exact Or.inl ⟨false,fun _ _ => if_pos h⟩
  have e (f : Table k) (z : Address k) : alarm f z i=seed f z s (-r).toNat :=
    if_neg h
  cases w : route k (-r).toNat with
  | none =>
    refine Or.inl ⟨seed (k:=k) (fun _ => false) (fun _ => false) s (-r).toNat,?_⟩
    exact fun f z => (e f z).trans (background _ _ _ _ _ w)
  | some a =>
    cases a with
    | data a => exact Or.inr (Or.inl ⟨a,fun f z => (e f z).trans (raw f z s w)⟩)
    | index q => exact Or.inr (Or.inr ⟨q,fun f z => (e f z).trans (raw f z s w)⟩)

theorem single (a : Address k) :
    ∃r, (∀f z, alarm f z r=f a) ∧
      ∀ (f g : Table k) z,(∀b,b≠a → f b=g b) →
        ∀j,j≠r → alarm f z j=alarm g z j := by
  obtain ⟨i,_,h,t⟩ := edit a
  refine ⟨-↑i-origin k (station k),?_,?_⟩
  · intro f z
    rw [alarm,install,HiddenTile.Fir.view,RingScan.row,
      show origin k (station k)+(-↑i-origin k (station k))= -↑i by omega]
    simp [h]
  intro f g z e j n
  simp only [alarm,install,HiddenTile.Fir.view,RingScan.row]
  split
  · rfl
  exact t f g _ _ e _ (by omega)

end Rule30.Selector
