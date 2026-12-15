import Rule30.CompassBellApertureSevenSoundCouplet
import Rule30.CompassBellApertureSevenSoundReception

/-! A literal pair 00 at the same time as the first two temporal
zeros. The latter test needs only a single bit of memory. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Two
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Canal (Lower)

structure Both (x : Row) (t : Nat) : Prop where
  ready : Two.ready x
  error : Error x t
  now : Two.alarm.fires (run x t)
  earlier : ∀ i<t,¬Two.alarm.fires (run x i)

variable {x : Row} {t m : Nat} {b : Bool}

theorem both (h : Lower x 0 0) (a : First x t) (v : t%13=11)
    (g : Canal.Pulse (run x t) 0) : Both x (t+99) := by
  obtain ⟨f,e⟩ := passage g
  have p : ∀i<t+99,run x i (-31)=pulse i := by
    intro i l
    by_cases z : i<t
    · have q : Quiet x i := fun j u => a.2 j (by omega)
      exact q.lower h 31
    rw [show i=t+(i-t) by omega,run_add,f _ (by omega)]
    rw [pulse,pulse,show (11+(i-t))%13=(t+(i-t))%13 by omega]
  rw [←run_add] at e
  have l := ((Two.alarm_iff _).mp e).2
  have k : low (run x (t+99-1)) := by
    constructor
    · rw [p _ (by omega),pulse,show (t+99-1)%13=5 by omega];rfl
    change run x (t+99-1+1) (-31)=false
    rw [Nat.sub_add_cancel (by omega : 1≤t+99)]
    exact l
  refine ⟨initial h,⟨by omega,p,?_,k⟩,e,fun i u => clear (initial h) (fun j y => p j (by omega))⟩
  rw [pulse,show (t+99)%13=6 by omega];rfl

theorem silent (h : Lower x 0 0) (q : ¬Watched.alarm.eventually x) : steady x := by
  intro i
  exact Quiet.lower (s:=x) (t:=i) (fun j _ e => q ⟨j,e⟩) h 31

theorem direct (h : Shell.At x t m true) : Both x (Shell.date t m+98) := by
  have g := (Shell.reaches h (Shell.distance t m)).2
  rw [show Shell.base t m-41*↑(Shell.distance t m)=0 by unfold Shell.base Canal.site;omega,
    ←run_add,show t+(57+129*Shell.distance t m)=Shell.date t m-1 by
      unfold Shell.date Shell.distance;omega] at g
  have r := both (Shell.start h) (Shell.first h) (by unfold Shell.date;omega) g
  rwa [show Shell.date t m-1+99=Shell.date t m+98 by unfold Shell.date;omega] at r

theorem silentInput (h : Shell.At x t m false) : steady x := by
  apply silent (Shell.start h)
  rintro ⟨i,e⟩
  by_cases l : i≤t
  · exact Shell.untouched h i (by omega) e
  rw [show i=t+(i-t) by omega,run_add] at e
  exact Canal.absent (Shell.off h) ⟨_,e⟩

theorem output (h : Shell.At x t m b) :
    (Two.alarm.eventually x ↔ b=true) ∧ (hears x ↔ b=true) ∧
      (inlet.eventually x ↔ b=true) := by
  cases b
  · have f := (silentInput h).safe (initial (Shell.start h))
    exact ⟨iff_of_false f.2.2 (by decide),iff_of_false f.1 (by decide),iff_of_false f.2.1 (by decide)⟩
  have z := direct h
  exact ⟨iff_of_true ⟨_,z.now⟩ rfl,iff_of_true z.error.first.1 rfl,
    iff_of_true ⟨_,(z.error.request z.ready).2.1⟩ rfl⟩

end Rule30.Watched.Control.Seven.Edge.Sound.Two
