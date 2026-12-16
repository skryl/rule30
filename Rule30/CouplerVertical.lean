import Rule30.CouplerVerticalPrior
import Rule30.QueueVetoAlarm

/-! A receiver reading only site −30 on every ordinary tick. The
word is fixed once and for all. It contains a nonperiodic prefix
and two later high bits which cannot straddle the last blind interval. -/
namespace Rule30.Coupler
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet
namespace Vertical
open QueueVeto.Contact

variable {x y : Row} {t T n : Nat}

private theorem adjacent (p : Nat) :
    ¬(ground p 30=true ∧ ground (p+1) 30=true) := by
  have r : ∀ i : Fin 13, ¬(ground i.val 30=true ∧ ground (i.val+1) 30=true) :=
    by decide +kernel
  have g := r ⟨p%13,by omega⟩
  simpa only [ground,field,Nat.mod_mod,show (p%13+1)%13=(p+1)%13 by omega] using g

private theorem impossible (h : Prior x T) (m : Match x t)
    (l : ∀ u<n, run x (T+u) (-30)=ground (4+u) 30)
    (g : 143≤n) (b : t+52<T+n) : False := by
  have a := h.recent m
  by_cases u : T≤t+39
  · refine different 30 (4+(t+39-T)) fun j z => ?_
    rw [Nat.add_assoc,←l _ (by omega),show T+(t+39-T+j)=t+39+j by omega]
    exact m.header _ z
  apply adjacent (4+(t+114-T))
  constructor
  · rw [←l _ (by omega),show T+(t+114-T)=t+114 by omega,m 114 (by decide)]
    decide +kernel
  rw [Nat.add_assoc,←l _ (by omega),show T+(t+114-T+1)=t+115 by omega,m 115 (by decide)]
  decide +kernel

theorem first (h : Prior x T) (l : trace y 0 4 72) (p : Pulse (run y 72) 0)
    (agree : ∀ u≤206, run x (T+u) (-30)=run y u (-30)) :
    Onset (fires x) (T+206) := by
  refine ⟨⟨by omega,?_⟩,?_⟩
  · intro j r
    rw [show T+206-115+j=T+(91+j) by omega,agree _ (by omega)]
    exact marked p _ r
  rintro u b ⟨k,m⟩
  exact impossible (n:=143) h m
    (fun i r => (agree i (by omega)).trans (onClock l p i r)) (by decide) (by omega)

theorem never (h : Prior x T) (l : Lower (run x T) 0 4) (g : Off (run x T) 0)
    (t : Nat) : ¬fires x t := by
  rintro ⟨k,m⟩
  apply impossible (n:=143+t) h m _ (by omega) (by omega)
  intro u _
  have e : Ancestry.Quiet (run x T) 0 u := fun j _ => by simpa using g 0 j
  rw [run_add]
  exact Ancestry.wall l e 30

end Vertical
end Rule30.Coupler
