import Rule30.CompassBellCrestTempoFieldCarryLiltField

/-! One eleven-tick window on one stationary cell, checked at every tick.
An unchanged orbit is periodic from the start. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Lilt
open Pulse (Word)
open Recur
open Choral


open Rule30.HiddenTile.Oak (wave)

def hears (r : Nat → Row) (t : Nat) :=
  ∀i<11,r (t-10+i) Rule30.HiddenTile.Oak.station=key.testBit i
def missed (r : Nat → Row) (t : Nat) :=
  447673≤t ∧ ¬(hears r t ↔ hears r (t-447663))
def first (r : Nat → Row) (t : Nat) :=
  missed r t ∧ hears r (t-447663) ∧ ∀i<t,¬missed r i
def pulse (k : Nat) := period*k+9228
def clock (n : Nat) := pulse (Peal.atTurn n)
def background := run Choral.quiet

variable {m : Menu} {r v : Nat → Row} {x y : Row} {t i k : Nat}

theorem equal (g : Choral.Loaded m 0 x) (h : Choral.Loaded m 0 y) (p : x 0=y 0) (t : Nat) :
    run x t Rule30.HiddenTile.Oak.station=run y t Rule30.HiddenTile.Oak.station := by
  let k := t/period
  let i := t%period
  have f := g.live k
  have q := h.live k
  have a := compare f.1.covered q.1.covered
    (by rw [f.2,q.2,p]) (t:=i) (by unfold i period;omega)
  rw [show t=period*k+i by unfold i k period;omega,run_add,run_add]
  exact a

theorem steady (t : Nat) : background (t+447663) Rule30.HiddenTile.Oak.station=background t Rule30.HiddenTile.Oak.station := by
  rw [background,Nat.add_comm,run_add]
  exact equal Choral.reset.1 (Choral.loaded []).1
    (Choral.reset.2.trans (Choral.loaded []).2.symm) t

theorem congruent (h : ∀i<11,r (t-10+i) Rule30.HiddenTile.Oak.station=v (t-10+i) Rule30.HiddenTile.Oak.station) :
    hears r t ↔ hears v t := by
  constructor
  · exact fun a i l => (h i l).symm.trans (a i l)
  exact fun a i l => (h i l).trans (a i l)

theorem cadence (l : 447673≤t) : hears background t ↔ hears background (t-447663) := by
  have h (i : Nat) : background (t-10+i) Rule30.HiddenTile.Oak.station=background (t-447663-10+i) Rule30.HiddenTile.Oak.station := by
    rw [←steady (t-447663-10+i),show t-447663-10+i+447663=t-10+i by omega]
  constructor
  · exact fun a i g => (h i).symm.trans (a i g)
  exact fun a i g => (h i).trans (a i g)

theorem quiet (t : Nat) : ¬missed background t := fun m => m.2 (cadence m.1)

theorem head (b : Bool) :
    (∀i : Fin 11,wave b (34+i.val)=key.testBit i.val) ↔ b=false := by
  cases b <;> decide +kernel

theorem pulseAt {a : Nat → Bool} (h : Recur.Signals r a) (k : Nat) :
    hears r (pulse k) ↔ a k=false := by
  have p (i : Nat) (l : i<11) : r (pulse k-10+i) Rule30.HiddenTile.Oak.station=wave (a k) (34+i) := by
    rw [show pulse k-10+i=Recur.anchor k+(34+i) by unfold pulse Recur.anchor;omega]
    exact h k _ (by omega)
  rw [←head]
  constructor
  · exact fun g i => (p i.val i.isLt).symm.trans (g i.val i.isLt)
  exact fun g i l => (p i l).trans (g ⟨i,l⟩)

theorem present : hears background (pulse 0) ∧ ¬hears background (pulse 1) := by
  rw [background,Choral.quiet,pulseAt (Choral.signals []),pulseAt (Choral.signals [])]
  exact ⟨rfl,by decide⟩

theorem timing (n : Nat) :
    clock n=Choral.contact n+613 ∧ clock n+31291=Peal.alert n ∧
      clock n=447663*n+755333 ∧ 447673≤clock n := by
  unfold clock pulse period Peal.atTurn Choral.contact Peal.alert
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Lilt
