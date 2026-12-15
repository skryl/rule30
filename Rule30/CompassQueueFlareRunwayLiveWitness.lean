import Rule30.CompassQueueFlareRunwayLiveClock
import Rule30.CompassQueueFlareRunwayLivePositive
import Rule30.CompassQueueFlareRunwayLiveNegative
import Rule30.CompassQueueFlareRunwayLiveVeto

/-! Exact report dates on the second program with the same detector.
A date of 28644 denotes permanent absence. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Runway.Live

def date : Tape → Nat
  | .single true => 5394
  | .pair false true => 12251
  | .pair true true => 19825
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
    · exact ten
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
    Veto (.single true) 0 74 ∧ Veto (.single true) 610 676 :=
  ⟨immediate zero,denied (by decide) (.inr ⟨56,by decide⟩) cutOne⟩

theorem directVeto :
    Veto (.pair false true) 6 69 ∧ Veto (.pair true true) 4866 4932 :=
  ⟨denied (by decide) (.inr ⟨1,by decide⟩) cutZeroOne,
    denied (by decide) (.inr ⟨443,by decide⟩) cutOneOne⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Runway.Live
