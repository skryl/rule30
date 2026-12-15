import Rule30.CompassBellApertureSevenSoundPortClashPrefix

/-! Inequality from a missing high. The east-only and west-only
cases report in neighboring clock cycles. The coincident case has
neither temporary nor late losses. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Clash
open Watched.Control.Seven.Edge Packet
open Sound.Port (West)
open Stride (lane lowerMany)
open Meet (Regular FirstLoss)

variable {x : Row} {m n j t u d : Nat}

theorem fromTrace (l : m≤n) (a : trace (run (row m n) (date m)) 0 11 d)
    (h : t≤date m+d) : Regular (run (row m n) t) t := by
  by_cases b : t≤date m
  · exact before l b
  have e : Lower (run (run (row m n) (date m)) (t-date m)) 0 (11+(t-date m)) := by
    by_cases f : t-date m=d
    · rw [f];exact a.2
    exact (a.1 _ (by omega)).1
  rw [←run_add,show date m+(t-date m)=t by omega] at e
  exact Meet.plain (e.phase (by unfold date at *;omega))

theorem tie (m t : Nat) : Regular (run (row m m) t) t := by
  by_cases a : t≤date m+2
  · exact fromTrace (Nat.le_refl m) (close m).1 a
  exact Meet.plain (held (by omega)).1

theorem signal (w : Lower (run x t) 0 t) (h : hit (run x t) 0) (d : t%13=11)
    (p : ∀i≤t, Regular (run x i) i) : FirstLoss x (t+1) := by
  have a := (atZero _).mpr h
  have b := (Sound.inverted w a).2 3
  have g := Sound.disturbed w a d
  have u : (t+1)%13=12 := by omega
  have c : run x (t+1) (-4)=true := by
    rw [run,show (-4:Int)=0-↑(3+1:Nat) by decide,b]
    simp only [ground,field,u];rfl
  rw [Sound.face,Prod.mk.injEq,Prod.mk.injEq,Prod.mk.injEq] at g
  refine ⟨fun i l=>p i (by omega),u,?_,g.2.2.2,?_⟩
  · rw [Meet.gate,c,run,g.1,g.2.1,g.2.2.1]
    rfl
  exact (Sound.alarmBit_iff _).mpr (Sound.disturbed w a d)

theorem westFirst (h : m<n) : FirstLoss (row m n) (date m+14) := by
  obtain ⟨a,b⟩ := emit h
  apply signal (t:=date m+13)
  · rw [run_add]
    exact b.2.phase (by unfold date;omega)
  · rw [run_add]
    exact a.1
  · unfold date;omega
  exact fun _ g=>fromTrace (Nat.le_of_lt h) b g

theorem eastFirst (h : n<m) : FirstLoss (row m n) (date n+27) := by
  rw [show date n+27=Meet.contact n+1 by unfold date Meet.contact;omega]
  apply (Meet.arrival n).copy
  intro i l v g _
  exact ((flight m n i).2 _ (by unfold pin date;unfold Meet.contact at l;omega)).symm

theorem exact (m n : Nat) : Sound.alarmBit.eventually (row m n) ↔ m≠n := by
  constructor
  · rintro ⟨t,q⟩ rfl
    exact (tie m t).silent q
  intro h
  rcases Nat.lt_or_gt_of_ne h with a | a
  · exact ⟨_,(westFirst a).hit⟩
  exact ⟨_,(eastFirst a).hit⟩

theorem clock (m n : Nat) : Meet.stopped (row m n) ↔ m≠n := by
  constructor
  · rintro ⟨t,q⟩ rfl
    exact Bool.false_ne_true ((tie m t).intact.symm.trans q)
  intro h
  rcases Nat.lt_or_gt_of_ne h with a | a
  · exact ⟨_,(westFirst a).first.2.1⟩
  exact ⟨_,(eastFirst a).first.2.1⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Clash
