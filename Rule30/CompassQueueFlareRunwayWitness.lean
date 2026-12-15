import Rule30.CompassQueueFlareRunwayClock
import Rule30.CompassQueueFlareRunwayLong
import Rule30.CompassQueueFlareRunwayPairs
import Rule30.CompassQueueFlareRunwaySingles
import Rule30.CompassQueueFlareRunwayOriginal
import Rule30.CompassQueueFlareRunwayParent
import Rule30.CompassQueueFlareRunwayChild
import Rule30.CompassQueueFlareRunwayVacant

/-! Complete stationary detector histories on the seven rows and
nine one-cell interventions. The unknown negative and edited runs
are excluded through every tick after the finite scan as well. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Runway

def date : Tape → Nat
  | .single true => 3190
  | .pair false true => 2779
  | .pair true true => 5118
  | .pair true false => 27326
  | _ => 28644

variable (s : Tape)

theorem tables : Good 0 0 (date s) (bits s) := by
  cases s with
  | empty => exact emptyTape
  | single a => cases a;exact zero;exact one
  | pair a b =>
    cases a <;> cases b
    · exact zeroZero
    · exact zeroOne
    · exact long
    exact oneOne

theorem exact (t : Nat) :
    alarm.fires (run (start s) t) ↔ t<28644 ∧ t=date s :=
  account (prepared _) (.inl rfl) (bottom _) (tables s) t

theorem eventual : alarm.eventually (start s) ↔ date s<28644 := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨l,rfl⟩ := (exact s t).mp h
    exact l
  exact fun h => ⟨date s,(exact s _).mpr ⟨h,rfl⟩⟩

def Veto (s : Tape) (d j : Nat) :=
  ∀ t,¬alarm.fires (Duet.edit (start s) d ↑j t)

theorem denied {s : Tape} {d j : Nat} (p : d≠0) (h : Safe d j)
    (q : Good d j 28644 (bits s)) : Veto s d j := by
  intro t
  have e := account (prepared _) h (bottom _) q t
  rw [Line,if_neg p] at e
  exact fun g => by have z := e.mp g;omega

theorem immediate {s : Tape} (q : Good 0 0 28644 (bits s ^^^ 2^32)) : Veto s 0 74 := by
  intro t
  rw [Duet.edit,if_neg (by omega),run,Nat.sub_zero,start,
    show (↑(74:Nat):Int)=42+↑(32:Nat) by decide,switch]
  have e := account (prepared _) (.inl rfl) (bottom _) q t
  rw [Line,if_pos rfl] at e
  exact fun g => by have z := e.mp g;omega

theorem singletonVeto :
    Veto (.single true) 0 74 ∧ Veto (.single true) 98 164 :=
  ⟨immediate zero,denied (by decide) (.inr ⟨9,by decide⟩) cutOne⟩

theorem directVeto :
    Veto (.pair false true) 6 69 ∧ Veto (.pair true true) 770 836 :=
  ⟨denied (by decide) (.inr ⟨1,by decide⟩) cutZeroOne,
    denied (by decide) (.inr ⟨70,by decide⟩) cutOneOne⟩

theorem descentVeto :
    Veto (.pair true false) 0 74 ∧
    Veto (.pair true false) 770 836 ∧
    Veto (.pair true false) 770 830 ∧
    Veto (.pair true false) 818 878 ∧
    Veto (.pair true false) 7090 7140 :=
  ⟨immediate cutFirst,denied (by decide) (.inr ⟨70,by decide⟩) cutMiss,
    denied (by decide) (.inr ⟨70,by decide⟩) cutWritten,
    denied (by decide) (.inr ⟨75,by decide⟩) cutParent,
    denied (by decide) (.inr ⟨645,by decide⟩) cutChild⟩

theorem redirect :
    Copy.flip (start (.pair true true)) 74=start (.pair false true) :=
  switch (bits (.pair true true)) 32

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Runway
