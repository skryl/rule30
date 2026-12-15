import Rule30.WatchHeadCanalNearVeto

/-! Interchange the tag and two-counter inputs without changing
the clock visible to the observer through the first break.
On negative inputs the entire columns agree. -/
namespace Rule30.SparseTag.Tide.Near
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Queue.Flare
open Column.Heartbeat (lost breaks pulse)
open Cable.Oscillator (count calibrated)
open Two.Feedback.Five.Watch
set_option maxRecDepth 4500
open Beat (tempo)

theorem sameBreak {x y : Row} {d : Nat} (u : Armed x (Flare.site 0)) (v : Armed y (Flare.site 0))
    (p : breaks x d) (q : breaks y d) (i : Nat) (l : i≤d) :
    run x i 2=run y i 2 := by
  rcases Nat.eq_or_lt_of_le l with rfl|h
  · exact p.1.2.2.trans q.1.2.2.symm
  have a := (Column.Heartbeat.clock u ((Column.Heartbeat.first_miss u).mp p)).2.1 i h
  have b := (Column.Heartbeat.clock v ((Column.Heartbeat.first_miss v).mp q)).2.1 i h
  exact a.trans b.symm

variable (B : Nat) (xs : Bits) (n : Nat) (a : size xs.length n≤B)
include a

theorem running (X Y : Nat) (h : ¬(Y%2=0 ∧ X=0)) (i : Nat) :
    run ((code B).row (raw xs n false)) i 2=Window.samples X Y i := by
  rw [undisturbed B xs n a,Window.waiting _ _ h,Column.Heartbeat.pattern]
  simp

theorem stopped :
    let Y := tempo B-14
    let z := (code B).row (raw xs n true)
    let d := due (tempo B)
    breaks z d ∧ breaks (Window.machine 0 Y) d ∧
    (∀i≤d,run z i 2=Window.samples 0 Y i) ∧
    Window.recover d=Y := by
  dsimp only
  have m := Beat.clearance B xs n a
  have l := (window xs n).1
  have j := Beat.aligned B
  have e : tempo B-14+14=tempo B := by omega
  have p := (onTime B xs n true a (due (tempo B))).mpr ⟨rfl,rfl⟩
  have q : breaks (Window.machine 0 (tempo B-14)) (due (tempo B)) :=
    (Window.firstLost _ _ _).mpr ⟨by omega,rfl,by rw [e];rfl⟩
  refine ⟨p,q,?_,?_⟩
  · have h : Armed ((code B).row (raw xs n true)) (Flare.site 0) := by
      rw [encoded B xs n true a]
      exact Window.armed (enabled B xs n true a)
    exact sameBreak h (Window.setup ..) p q
  have t := Window.inverse (tempo B-14)
  rw [e] at t
  exact t

omit a in
private theorem combined (L : Nat → Nat) (f : Nat → Bits → Row) (w : Bits) :
    (Beat.stack L f).row w=(Beat.encode (L w.length) (f w.length)).row w := rfl

omit a in
theorem automatic (b : Bool) :
    let w := raw xs n b
    let x := autoCode.row w
    (Beat.simulation Window.alarm).Rel (CTS.initial program w) x ∧
    ((∃t,lost x t) ↔ Reaches (CTS.initial program w)) ∧
    ((∀i,run x i 2=pulse i) ↔ ¬Reaches (CTS.initial program w)) := by
  have h : autoCode.row (raw xs n b)=(code (size xs.length n)).row (raw xs n b) := by
    unfold autoCode code
    rw [combined,length]
  dsimp only
  rw [h]
  have e := Nat.le_refl (size xs.length n)
  refine ⟨initialized _ xs n b e,(receiver _ xs n b e).1,?_⟩
  rw [source]
  cases b
  · exact iff_of_true (undisturbed _ xs n e) (by decide)
  have g := (onTime _ xs n true e _).mpr ⟨rfl,rfl⟩
  apply iff_of_false _ (by simp)
  intro p
  have m := g.1.1
  apply Column.Heartbeat.incompatible g.1
  rw [p,p,pulse,pulse,show (due (tempo (size xs.length n))-11)%11=
    due (tempo (size xs.length n))%11 by omega]

end Rule30.SparseTag.Tide.Near
