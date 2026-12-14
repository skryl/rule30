import Rule30.CompassDuetSignal

/-!
With the XOR gate the observer accepts three successive ordinary
intervals as a single command on every alternate X. Its duration
and next row are exact. The other header accepts one at a time.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Duet.Panel
open Radix (Program)
open Ruler (frame)
variable (q : Panel)

theorem ordinary (p : Program) (c t : Nat)
    (u : 0≠Gray.index (entry p c) ∨ q.mode=true) :
    q.event (q.row (entry p c)) t=
      decide (t=q.span (entry p c) (entry p (c+1))) := by
  rw [event,q.same u]
  exact Radix.Panel.alarm q (Radix.step (w:=2) (by decide) (1::p) c) t

theorem accelerated (p : Program) (x t : Nat)
    (u : q.raw (q.row (entry p (2*x)))=true) :
    q.event (q.row (entry p (2*x))) t=
      decide (t=q.span (entry p (2*x)) (entry p (2*x+3))) := by
  rw [event,q.triple (starting p x) u,←(immediate p x).2,q.threeIntervals]
  have h : 0<q.span (entry p (2*x+1)) (entry p (2*x+2)) := by
    have g := Radix.step (w:=2) (by decide) (1::p) (2*x+1)
    rw [Radix.Panel.span]
    exact Nat.mul_pos (q.e.positive _) (Nat.sub_pos_of_lt (Radix.Panel.future g))
  split
  · rw [show ∀ l : Option (List Nat), (l.map (0 :: ·)).isSome=l.isSome by intro l;cases l <;> rfl]
    have b : Radix.Panel.event q 2 (q.row (entry p (2*x+1))) (t-2*q.last 0)=
        decide (t-2*q.last 0=q.span (entry p (2*x+1)) (entry p (2*x+2))) :=
      Radix.Panel.alarm q (Radix.step (w:=2) (by decide) (1::p) (2*x+1)) _
    rw [Radix.Panel.event] at b
    rw [b]
    exact decide_eq_decide.mpr (by omega)
  rw [decide_eq_false (by omega)]
  rfl

theorem directAlarm (u : q.mode=false) (p : Program) (x t : Nat) :
    q.event (q.row (direct p x)) t=decide (t=q.span (direct p x) (direct p (x+1))) := by
  cases h : (upper p x).testBit 0
  · rw [direct,direct,(atZero h).1,(atZero h).2]
    exact q.accelerated p x t (by rw [(q.reads h).1,u];rfl)
  rw [direct,direct,(atOne h).1,(atOne h).2]
  exact q.ordinary p (2*x+1) t (.inl (later p x))

theorem directNext (p : Program) (x : Nat) :
    frame (q.row (direct p x)) (q.span (direct p x) (direct p (x+1)))=
      q.row (direct p (x+1)) := by
  have h := (q.reaches (w:=2) (by decide) (1::p) (slot p x) (slot p (x+1)-slot p x)).2.2
  rw [Radix.Panel.elapsed,Nat.add_sub_of_le (Nat.le_of_lt (ahead p x))] at h
  exact h

end Rule30.Rotor.Front.Pair.Compass.Duet.Panel
