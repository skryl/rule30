import Rule30.WatchHeadCanalOscillatorRaw

/-! A single-cell change on the marked head restores the oscillator
forever. The moving boundary itself remains decisive on every tick
between the launch and the receiving gate. -/
namespace Rule30.SparseTag.Tide.Beat
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry renaming flip → flipCell
open Rotor.Front.Pair.Compass.Queue.Tower (trial)
open Rotor.Front.Pair.Compass.Queue.Flare
open Column.Heartbeat (pulse lost breaks)
open Cable.Oscillator
set_option maxRecDepth 4500

variable (B : Nat) (xs : Bits) (n : Nat) (b : Bool)

def flying (t : Nat) := run (start B xs n b) t
def interrupt (t : Nat) := flipCell (flying B xs n b t) (cell B t)

theorem single (t : Nat) (i : Int) :
    interrupt B xs n b t i≠flying B xs n b t i ↔ i=cell B t := by
  by_cases h : i=cell B t <;> simp [interrupt,flipCell,trial,h]

variable (a : size xs.length n≤B)
include a

theorem coast (t : Nat) (e : time xs n≤t) :
    Fresh (tempo B) (flying B xs n b t) t :=
  fresh (sender xs n b).ready (fits B xs n a) t e

omit a in
theorem journey (t : Nat) (e : time xs n≤t) (h : t≤tempo B) :
    (flying B xs n b t (cell B t) ^^ Carrier.ray Cable.cold t 1)=b := by
  rw [flying,start,cell,Cable.Oscillator.exposed _ _ h]
  exact carried xs n b t e

theorem edited (t : Nat) (e : time xs n≤t) :
    Fresh (tempo B) (interrupt B xs n b t) t := by
  intro i l
  change i<cell B t at l
  rw [interrupt,flipCell,trial,if_neg (by omega)]
  exact coast B xs n b a t e i l

theorem toggled (t : Nat) (e : time xs n≤t) (h : t≤tempo B) :
    (∃j,lost (interrupt B xs n b t) j) ↔ b=false := by
  have l (x y : Bool) : (!x)≠y ↔ (x ^^ y)=false := by cases x <;> cases y <;> decide
  rw [Cable.Oscillator.detects h (aligned B) (edited B xs n b a t e)]
  change interrupt B xs n b t (cell B t)≠_ ↔ _
  rw [interrupt,flipCell,trial,if_pos rfl,l,journey B xs n b t e h]

theorem reversal (t : Nat) (e : time xs n≤t) (h : t≤tempo B) :
    Prefix.alarm.eventually (interrupt B xs n b t) ↔ b=false := by
  rw [Prefix.hears,←Column.Heartbeat.event (ready h (edited B xs n b a t e)),
    toggled B xs n b a t e h]

theorem healed (t : Nat) (e : time xs n≤t) (h : t≤tempo B) (j : Nat) :
    run (interrupt B xs n true t) j 2=pulse (t+j) := by
  have l : ¬Rotor.Front.Pair.Compass.Queue.Flare.rings (interrupt B xs n true t) := by
    rw [←Prefix.hears,reversal B xs n true a t e h]
    decide
  have p := (Column.Heartbeat.rhythm (ready h (edited B xs n true a t e)) l).2.1 j
  rw [p,pulse,pulse,show (j+7*(8*t%11))%11=(t+j)%11 by omega]

theorem intervention :
    let q := clock B xs n b a
    let x := Fork.cut q (address xs.length n+1) (time xs n)
    (Prefix.alarm.eventually x ↔ b=false) ∧ ((∃t,lost x t) ↔ b=false) := by
  dsimp only
  rw [Fork.cut,location,actual]
  have v : time xs n≤tempo B := by have := fits B xs n a;omega
  exact ⟨reversal B xs n b a _ (Nat.le_refl _) v,toggled B xs n b a _ (Nat.le_refl _) v⟩

theorem forever (j : Nat) :
    let q := clock B xs n true a
    let x := Fork.cut q (address xs.length n+1) (time xs n)
    run x j 2=pulse (time xs n+j) := by
  dsimp only
  rw [Fork.cut,location,actual]
  exact healed B xs n a _ (Nat.le_refl _) (by have := fits B xs n a;omega) j

end Rule30.SparseTag.Tide.Beat
