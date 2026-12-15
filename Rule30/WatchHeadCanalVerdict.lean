import Rule30.WatchHeadCanalQueue

/-! A generated one launches a packet, while the empty and zero
branches enter the closed silent set. Separation is arbitrary, with
no deadline in the initial row. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option Elab.async false

private theorem emitted : inspect sends 1142 0 (fuel [true])=true := by decide +kernel
private theorem empty : inspect sleeps 260 0 (fuel [])=true := by decide +kernel
private theorem no : inspect sleeps 273 0 (fuel [false])=true := by decide +kernel

theorem starts (n : Nat) :
    trace (board n [true]) (site n) 0 1142 ∧
    Pulse (run (board n [true]) 1142) (site n) :=
  signal emitted _

theorem each (n i : Nat) :
    First (board n [true]) (site n-41*↑i) (1142+129*i) ∧
    Pulse (run (board n [true]) (1142+129*i)) (site n-41*↑i) :=
  deliver (starts n).1 (starts n).2 _

theorem first (n : Nat) : Watched.Control.First (board n [true]) (1142+129*n) :=
  fires (each n n).1

theorem blank (n : Nat) : ¬Watched.alarm.eventually (board n []) :=
  absent (silent empty (site n))

theorem zero (n : Nat) : ¬Watched.alarm.eventually (board n [false]) :=
  absent (silent no (site n))

theorem exact (n : Nat) (w : List Bool) (h : w.length≤1) :
    Watched.alarm.eventually ((code n).row w) ↔ FirstMark.marked w := by
  rw [placed]
  match w with
  | [] =>
    rw [show FirstMark.marked [] ↔ False from
      (FirstMark.classification .blank).trans (by decide)]
    exact iff_false_intro (blank n)
  | [false] =>
    rw [show FirstMark.marked [false] ↔ False from
      (FirstMark.classification .z).trans (by decide)]
    exact iff_false_intro (zero n)
  | [true] => exact ⟨fun _ => ⟨1,FirstMark.made.2⟩,fun _ => ⟨_,(first n).1⟩⟩
  | _::_::_ => simp at h

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
