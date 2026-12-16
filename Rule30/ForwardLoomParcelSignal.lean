import Rule30.ForwardLoomParcelSource

/-! Reversing the actual final packet bit at the write controls
the entire subsequent alarm criterion, for every continuation. -/
namespace Rule30.ForwardLoom.Parcel
open Seam Cycle Watched

def outcome (X : Row) (j : Nat) (w : Word) : Option Nat → Prop
  | none => Cycle.Safe X
  | some i => Strike X (j+Harvest.clockIndex w.length i)

theorem continuation {X : Row} {b : Bool} {w : Word} {x j : Nat}
    (g : low (home (b ^^ Harvest.orientation w)) x) (a : Route X j (Harvest.scan w x)) :
    outcome X j w (Harvest.report b w) := by
  have f := Harvest.response g
  cases h : Harvest.report b w <;> rw [h,Harvest.Result] at f
  · exact a.safe f
  exact a.strike f

theorem answer (b : Bool) (w : Word) :
    outcome (Parcel.input b w) 81 w (Harvest.report b w) := by
  have h := released b false w
  rw [Bool.xor_false] at h
  exact continuation h (through b w)

theorem opposite (b : Bool) (w : Word) :
    outcome (Parcel.edited b w) 43 w (Harvest.report (!b) w) := by
  have h := released b true w
  rw [Bool.xor_true] at h
  exact continuation h (altered b w)

theorem readout {X : Row} {b : Bool} {w : Word} {j : Nat}
    (g : outcome X j w (Harvest.report b w)) :
    (doubleLow X ↔ Halts CTS.next marked (Parcel.source b w)) ∧
    (alarm.eventually X ↔ Halts CTS.next marked (Parcel.source b w)) ∧
    (broken X ↔ Halts CTS.next marked (Parcel.source b w)) := by
  rw [criterion]
  cases h : Harvest.report b w <;> rw [h,outcome] at g
  · have a : ¬broken X := by
      rintro ⟨t,k⟩
      exact Bool.false_ne_true (k.symm.trans (g.high _))
    simp [g.intact,g.silent,a]
  have a : doubleLow X := ⟨_,g.first.1⟩
  have d : alarm.eventually X := ⟨_,g.packet.1.1⟩
  have v : broken X := ⟨_,g.missed.1⟩
  simp [a,d,v]

theorem exact (b : Bool) (w : Word) :
    (doubleLow (Parcel.input b w) ↔ Halts CTS.next marked (Parcel.source b w)) ∧
    (doubleLow (Parcel.edited b w) ↔ Halts CTS.next marked (Parcel.source (!b) w)) :=
  ⟨(readout (answer b w)).1,(readout (opposite b w)).1⟩
end Rule30.ForwardLoom.Parcel
