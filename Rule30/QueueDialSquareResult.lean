import Rule30.QueueDialSquareRead

/-! The stationary 000 is delayed by exactly 228 ticks from
actual exhaustion in both terminating runs. No launch timer or
preparation code is part of either detector. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Square
open Ruler (frame)
open Tower.Sentry.Canal
open Watched.Control.Seven.Edge.Sound (Quiet failure)
open Watched.Control.Seven.Edge.Sound.Port.Vertical (three quietColumn missing)

variable (x y : Bool)

theorem delivered (q : x≠y) (n : Nat) :
    First (row x y) (0-41*↑n) (packetTime x+129*n) :=
  (deliver (packet x y q).1 (packet x y q).2 n).1

theorem stationary (q : x≠y) :
    Watched.Control.Seven.Edge.Sound.Port.Vertical.first (three (row x y)) (emptyTime x+228) := by
  have h := delivered x y q 0
  rw [Int.natCast_zero,Int.mul_zero,Int.sub_zero,Nat.mul_zero,Nat.add_zero] at h
  have a : Watched.Control.First (row x y) (packetTime x) :=
    ⟨(atZero _).mpr h.1,fun i l e => h.2 i l ((atZero _).mp e)⟩
  have u : Lower (row x y) 0 0 := lower _ _ _
  have b := failure u a (by cases x <;> decide) (by cases x <;> decide)
  exact (missing b (by cases x <;> decide)).1

theorem silentColumn (t : Nat) : ¬three (row x x) t := by
  have u : Lower (row x x) 0 0 := lower _ _ _
  have g : ¬Watched.alarm.eventually (row x x) := by
    rintro ⟨i,l⟩
    exact quiet x 0 i ((atZero _).mp l)
  exact (quietColumn (Watched.Control.Seven.Edge.Sound.quiet u g) t).1

def column (x y : Bool) (t : Nat) :=
  if t<readTime x then run (row x y) t 0 else run (fork x) (t-readTime x) 0

theorem restored (q : x≠y) (t : Nat) : column x y t=Tower.Sentry.Canal.clock t := by
  rw [column]
  split
  · rename_i h
    have u : readTime x<packetTime x := by cases x <;> decide
    simpa using ((packet x y q).1.1 t (by omega)).1.current
  rename_i h
  have a (k : Nat) : Lower (run (fork x) k) 0 (readTime x+k) := by
    induction k with
    | zero => exact lower _ _ _
    | succ k ih => exact ih.next (veto x 0 k)
  have z := (a (t-readTime x)).current
  rwa [show readTime x+(t-readTime x)=t by omega] at z

theorem vetoed (q : x≠y) :
    (∀t,¬(column x y t=false ∧ column x y (t+1)=false ∧ column x y (t+2)=false)) ∧
    (∀done t,mark done (frame (fun i => fork x (i+↑(readTime x))) t)=false) := by
  refine ⟨?_,muted x⟩
  intro t
  rw [restored _ _ q,restored _ _ q,restored _ _ q]
  have a : ∀i:Fin 13,¬(Tower.Sentry.Canal.clock i.val=false ∧
      Tower.Sentry.Canal.clock (i.val+1)=false ∧ Tower.Sentry.Canal.clock (i.val+2)=false) := by
    decide +kernel
  have b := a ⟨t%13,by omega⟩
  simp only [Tower.Sentry.Canal.clock,Nat.mod_mod,
    show (t%13+1)%13=(t+1)%13 by omega,show (t%13+2)%13=(t+2)%13 by omega] at *
  exact b

theorem physical :
    let s := encoding.row (tape x y)
    let h := Halts CTS.next CTS.halted (start x y)
    s=(clock x y).x ∧ Binary.Loaded (clock x y) machine ∧
    (∀done,(∃t,mark done (frame s t)=true) ↔ h) ∧
    ((∃t,three s t) ↔ h) := by
  dsimp only
  rw [placed]
  refine ⟨rfl,loaded x y,answer x y,?_⟩
  rw [verdict]
  constructor
  · rintro ⟨t,q⟩ rfl
    exact silentColumn x t q
  intro q
  exact ⟨_,(stationary x y q).1⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Square
