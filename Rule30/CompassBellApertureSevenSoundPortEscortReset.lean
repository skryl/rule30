import Rule30.CompassBellApertureSevenSoundPortEscortArrival

/-!
At tick 139 a locked eleven-cell prefix restores the 13-clock
in phase. The true receiver keeps the resulting reference for
as many ticks as are supported by the western strip.
-/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Port.Escort
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Canal (Lower)

structure Full (x : Row) (q : Int) : Prop where
  initial : Strip x q
  tip : x q=false
  bridge : ∀s,131≤s → s<139 → run x s (q-57)=drive s
  wall : Lower (run x 139) (q-57) 8

variable {x : Row} {q : Int} {D : Nat}

theorem Full.first (h : Full x q) (s : Nat) (l : s<139) :
    run x s (q-57)=drive s := by
  by_cases a : s≤129
  · rw [h.initial.start.1 _ a,drive,if_pos a]
  by_cases b : s=130
  · subst s
    rw [h.initial.due.2,h.tip];decide
  exact h.bridge s (by omega) l

theorem Full.lock (h : Full x q) : Canal.Locked (run x 139) (q-57) 8 := by
  have k : reset.holds (run x 129) (q-57) := ⟨2,by decide,h.initial.packet h.tip⟩
  have d := checked k resetCheck (by
    rw [resetSize]
    intro s l
    rw [←run_add,h.first _ (by omega)])
  rw [resetSize,←run_add] at d
  exact ⟨h.wall,2040,by decide,d⟩

theorem restored {y : Row} {b : Int} (h : Canal.Locked y b 8) (t : Nat) :
    run y t b=Canal.clock (8+t) := by
  have a : Canal.Locked (run y t) b (8+t) := by
    induction t with
    | zero => exact h
    | succ _ ih => exact ih.step.2
  exact a.1.current

theorem Full.all (h : Full x q) (s : Nat) : run x s (q-57)=drive s := by
  by_cases l : s<139
  · exact h.first s l
  rw [drive,if_neg (by omega),if_neg l,show s=139+(s-139) by omega,run_add,restored h.lock,
    Canal.clock,Canal.clock,show (8+(s-139))%13=(12+(139+(s-139)))%13 by omega]

theorem Full.signal (h : Full x q) (D : Nat) : Signal x q D :=
  ⟨h.initial.detect.mpr h.tip,fun s _=>h.all s⟩

theorem Signal.read (h : Signal x q D) : x q=false := necessary h.1

end Rule30.Watched.Control.Seven.Edge.Sound.Port.Escort
