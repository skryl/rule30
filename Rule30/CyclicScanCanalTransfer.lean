import Rule30.CyclicScanCanalSignal

/-! The received operand, newly stored bit and next head are
identical to the remote live bit in both branches. A separate diagnostic
may change the remote contact or either one of the local writes. -/
namespace Rule30.CyclicScan.Canal
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false

open Meter (Trigger Clear Ready Stored Single Active Released restore interrupt changeData Remainder)

def lap (r m : Nat) := laps (Gate.stage m) (span r m)

variable {y : Nat → Row} {s n : Nat} {x : Row} {b : Bool}

private theorem single (a : Single x b) : x (-7)=b := by
  have h := a.1
  unfold Meter.tape Meter.bits at h
  split at h
  · split at h <;> exact (List.cons.inj h).1
  contradiction

theorem Linked.transfer (h : Linked y s n) :
    let t := 26*laps s n
    let e := y s (contact n)
    y t 5=e ∧ y (t+19) (-2)=e ∧ y (t+26) (-7)=e ∧
    Meter.tape (y (t+19))=[true,e] ∧ Meter.tape (y (t+26))=[e] := by
  dsimp only
  have a : Ready (y (26*laps s n)) (y s (contact n)) ∧
      Stored (y (26*laps s n+19)) (y s (contact n)) ∧
      Single (y (26*laps s n+26)) (y s (contact n)) := by
    cases e : y s (contact n) with
    | false =>
      have k := h.positive e
      refine ⟨k.arrival.ready,?_,k.release.2.1.2.2.2.1⟩
      rw [k.future]
      exact k.arrival.ready.write
    | true =>
      have k := h.negative e
      have p : Meter.Intact y (26*laps s n+19) := Meter.prior (k _)
      exact ⟨Meter.steady (k _),p.stored,(k.active.1 _).2.2.2⟩
  have r : ∀ b : Bool, (Meter.storage b).testBit 38=b := by decide
  exact ⟨a.1.bit,(a.2.1.2 38 (by decide)).symm.trans (r _),single a.2.2,
    a.2.1.pair.1,a.2.2.1⟩

theorem queue (r : Nat) (v : List Bool) :
    let e := Gate.survives (encode v)
    let t := 26*lap r (encode v).length
    let y := orbit r v
    y t 5=e ∧ y (t+19) (-2)=e ∧ y (t+26) (-7)=e ∧
    Meter.tape (y (t+19))=[true,e] ∧ Meter.tape (y (t+26))=[e] := by
  have p := (physical r v).1.transfer
  rw [(physical r v).2] at p
  exact p

theorem release (r : Nat) (v : List Bool) (h : CyclicBank.Stops (CyclicBank.beginTape v)) :
    let y := orbit r v
    let j := lap r (encode v).length
    Trigger y j ∧ Released y j ∧ Active (restore y j) ∧ Active (switched r v) := by
  have e := (value r v).mpr h
  have f := (physical r v).1
  have p := f.positive e
  obtain ⟨q,a⟩ := f.change
  rw [e] at a
  exact ⟨p,p.release,p.cancel,(q.negative a).active⟩

theorem active (r : Nat) (v : List Bool) (h : ¬CyclicBank.Stops (CyclicBank.beginTape v)) :
    let y := orbit r v
    let j := lap r (encode v).length
    Active y ∧ Released (switched r v) j ∧
      ∀ k, Released (interrupt y k) k ∧ Remainder (changeData y k) k := by
  have e := mt (value r v).mp h
  have z := (show ∀ a : Bool, ¬a=false → a=true by decide) _ e
  have f := (physical r v).1
  have p := f.negative z
  obtain ⟨q,a⟩ := f.change
  rw [z] at a
  exact ⟨p.active,(q.positive a).release,fun k => ⟨p.stopAt k,(p.stopLater k).2⟩⟩

end Rule30.CyclicScan.Canal
