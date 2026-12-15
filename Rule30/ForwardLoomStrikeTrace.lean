import Rule30.ForwardLoomStrikeResult

/-! The same orbit supplies the table and every raw launch,
up to and including the first marked state when present. -/
namespace Rule30.SparseTag.Strike
open Offset (raw chosen central)
open Rotor.Front.Pair.Compass.Queue.Flare
open ForwardLoom.Scale (detector)
open Focus.Path (state)

variable (d m n : Nat) (b : Bool)

theorem trace : Record.Trace (raw d m n b) (clock d m n b) := by
  have h := detects d m n b
  rw [encoded] at h
  refine ⟨loaded ..,rfl,rfl,Select.steady d (Offset.fields m n) b,?_,h⟩
  intro t l
  rw [Offset.length] at l
  exact (actual d m n b).2.2.2 _ (by omega)

theorem initialized :
    Record.simulation.Rel (CTS.initial program (raw d m n b)) (code.row (raw d m n b)) := by
  rw [encoded,←(actual d m n b).1]
  exact (trace d m n b).initial

theorem identity :
    raw d m n b=reference d (m+n) ↔ chosen m n ∧ m+b.toNat≠n+1 := by
  rw [reference]
  constructor
  · intro h
    have e := congrArg Offset.direct h
    rw [Offset.selected,central,←raw,Offset.selected] at e
    have a := Offset.value m n false
    rw [e,Offset.value] at a
    have g := Offset.existsCentral (m+n)
    have f := Offset.sum (m+n)
    have t : chosen m n := by unfold chosen at *;omega
    rw [Offset.center m n t,raw] at h
    have k := Select.receives d (Offset.fields m n) b
    rw [Select.entry,h,←Select.entry,Select.receives] at k
    exact ⟨t,(sensitivity m n b t).mp k.symm⟩
  rintro ⟨t,f⟩
  rw [Offset.center m n t,raw,←(sensitivity m n b t).mpr f]

theorem timed (f : raw d m n b=reference d (m+n)) :
    let i := index d (m+n)
    let w := raw d m n b
    let s := state program w i
    Record.stamp w i=(station d m n).ticks ∧ Couple.Path target w i ∧
      s=atPhase 3 (line (m+n)) ∧ Mark s := by
  dsimp only
  rw [(trace d m n b).time,f]
  refine ⟨?_,path d (m+n),generated ..,marked ..⟩
  rw [←ageEq]
  rfl

theorem parse (i : Nat) (v : Bits) :
    let c := clock d m n b
    let l := m+n
    c.parse (c.row (age d l)) (3*i) v=true ↔
      (chosen m n ∧ m+b.toNat≠n+1) ∧ i=index d l ∧ v=line l := by
  dsimp only
  rw [←identity d m n b]
  apply (clock d m n b).isolated rfl (arrival d (m+n))
  · rw [length];exact (lower ..).1
  rw [Offset.length];exact (lower ..).1

end Rule30.SparseTag.Strike
