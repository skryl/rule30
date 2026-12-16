import Rule30.CompassBellApertureSevenSoundPortRivetRise

/-! Every earlier test can be a genuine high-high contact.
For any count d of these contacts, either orientation can then
mark, while a third input leaves the oscillator intact forever. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet

open Bell.Crest.Scan

def ones (d : Nat) := 2^d-1
def family (d : Nat) (a b : Bool) :=
  Rise.pair (ones (d+a.toNat)) (ones (d+b.toNat))

variable {d i : Nat} {a b : Bool}

theorem operands (d i : Nat) (a b : Bool) :
    Rise.operands (family d a b) i=(decide (i<d+a.toNat),decide (i<d+b.toNat)) := by
  rw [family,Rise.operands,(Rise.counts _ _).1,(Rise.counts _ _).2,
    ones,ones,Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow_sub_one]

theorem running (d : Nat) (a b : Bool) : Rise.Ready (family d a b) d := by
  apply live.mp
  intro i l
  rw [operands,decide_eq_true (by omega : i<d+a.toNat),
    decide_eq_true (by omega : i<d+b.toNat)]

theorem high (a b : Bool) (l : i<d) :
    let x := row (family d a b)
    Pins (run x (26*i+24)) true true ∧ run x (date i) 0=true ∧
    Sound.alarmBit.fires (run (edit (run x (26*i+14))) 11) := by
  have v : Rise.Ready (family d a b) i := fun k g=>running d a b k (by omega)
  have u := reading (ready _) (live.mpr v)
  rw [operands,decide_eq_true (by omega : i<d+a.toNat),
    decide_eq_true (by omega : i<d+b.toNat)] at u
  exact ⟨u.1,u.2.bit,(switched v).2.mpr (running d a b i l)⟩

theorem bothOrders (d : Nat) (g : a≠b) :
    let w := family d a b
    Rise.FirstPass w d ∧ FirstLoss (row w) (date d) ∧
    Chain.First Rise.target (CTS.initial Rise.target.prog (Rise.seed w)) (Rise.command w d) := by
  have v : Rise.FirstPass (family d a b) d := by
    apply firstPass.mp
    refine ⟨live.mpr (running d a b),?_⟩
    rw [operands]
    cases a <;> cases b <;> simp_all
  exact ⟨v,(command v).2,(command v).1⟩

theorem tie (d : Nat) (a : Bool) (t : Nat) : Regular (run (row (family d a a)) t) t :=
  forever (ready _) (fun i=>by rw [operands]) t

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
