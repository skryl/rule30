import Rule30.TrackSpoolSpindleAxleDialMeterCycleRun

/-!
A real control bit in the emitted packet. It is the XOR of the mode
and an on-time true payload. Seven ticks later, this bit has fanned
out by exclusive-or to both data rays. Flipping just that bit replaces
the visible packet by the packet for the opposite mode.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Cycle
open Ruler (frame)
open Packet (Has agree evolve trit)
set_option maxHeartbeats 1350000
set_option maxRecDepth 6300

def write (p : Pair) (c : Bool) := if c then neg p else p
def toggle (x : Row) (j : Int) : Row := fun i=>if i=j-44 then !x i else x i
def Data (x : Row) (j : Int) (p : Pair) := Has x (j-54) 2 p.val

theorem gates : ∀e : Bool,∀p : Pair,∀b : Bool,
    (gate e p b).testBit 10=(e ^^ b) ∧ agree 2 (gate e p b) p.val=true ∧
    agree 2 (evolve (gate e p b) 7) (write p (e ^^ b)).val=true ∧
    (∀i : Fin 18,(gate (!e) p b).testBit i.val=
      if i.val=10 then !(gate e p b).testBit i.val else (gate e p b).testBit i.val) := by
  decide +kernel

variable {x : Row} {j : Int} {b e : Bool} {p : Pair}

theorem Show.raw (h : Show x j e p b) :
    x (j-44)=(e ^^ b) ∧ Data x j p ∧ Data (frame x 7) j (write p (e ^^ b)) := by
  have u := h 10 (by decide)
  obtain ⟨a,c,d,_⟩ := gates e p b
  rw [show j-54+↑(10:Nat)=j-44 by omega,a] at u
  exact ⟨u.symm,Has.replace h (by decide) c,
    (Dial.advance (b:=2) h 7 (by decide)).replace (Nat.le_refl _) d⟩

theorem Show.trit (h : Show x j false p b) :
    Has x (j-52) 16 (trit.state (key b)) := by
  have u := (Has.split (n:=2) (m:=16) h).2
  rw [show j-54+↑(2:Nat)=j-52 by omega] at u
  simpa [gate] using u

theorem Show.flip (h : Show x j e p b) : Show (toggle x j) j (!e) p b := by
  intro i l
  have a := (gates e p b).2.2.2 ⟨i,l⟩
  rw [a,toggle,h _ l]
  change (if i=10 then _ else _) = _
  split
  · rw [if_pos (by omega)]
  rw [if_neg (by omega)]

theorem Data.exclusive (h : Data x j p) : ¬Data x j (neg p) := by
  intro a
  have q := (h 0 (by decide)).trans (a 0 (by decide)).symm
  have z : ∀p : Pair,p.val.testBit 0≠(neg p).val.testBit 0 := by decide +kernel
  exact z p q

theorem Show.changed (h : Show x j e p b) :
    toggle x j (j-44)=(!x (j-44)) ∧ (∀i,i≠j-44 → toggle x j i=x i) ∧
    Data (frame (toggle x j) 7) j (neg (write p (e ^^ b))) ∧
    ¬Data (frame x 7) j (neg (write p (e ^^ b))) := by
  refine ⟨if_pos rfl,fun _ l=>if_neg l,?_,h.raw.2.2.exclusive⟩
  have a : ∀e b : Bool,∀p : Pair,write p ((!e) ^^ b)=neg (write p (e ^^ b)) :=
    by decide +kernel
  rw [←a]
  exact h.flip.raw.2.2

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Cycle
