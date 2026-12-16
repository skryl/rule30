import Rule30.TrackPairReadReport

/-! The serial monitor is one Boolean register and a period-three
clock. The absolute site calculation is a separate, unbounded
clock function. Neither reads or writes the simulated queue. -/
namespace Rule30.TrackPairRead.Serial
open Rotor.Front.Pair.Compass
open DoubleRelay.Bobbin.Track
set_option Elab.async false
set_option maxHeartbeats 1300000

def armed (f : Nat → Bool) : Nat → Bool
  | 0 => false
  | t+1 => if f t then decide (t%3=0) else armed f t

def fires (f : Nat → Bool) (t : Nat) := armed f t && f t && decide (t%3=2)

theorem lastHigh (f : Nat → Bool) (t : Nat) :
    armed f t=true ↔ ∃s,s<t ∧ s%3=0 ∧ f s=true ∧ ∀u,s<u → u<t → f u=false := by
  induction t with
  | zero => simp [armed]
  | succ t ih =>
    rw [armed]
    cases h : f t with
    | true =>
      simp only [if_true,decide_eq_true_eq]
      constructor
      · exact fun g => ⟨t,by omega,g,h,fun u l r => by omega⟩
      rintro ⟨s,l,m,_,b⟩
      by_cases k : s=t
      · rwa [←k]
      have v := b t (by omega) (by omega)
      rw [h] at v;contradiction
    | false =>
      rw [if_neg (by decide : ¬false=true),ih]
      constructor
      · rintro ⟨s,l,m,u,b⟩
        refine ⟨s,by omega,m,u,?_⟩
        intro j d g
        by_cases e : j=t
        · rwa [e]
        exact b j d (by omega)
      rintro ⟨s,l,m,u,b⟩
      have n : s≠t := by intro e;rw [e,h] at u;contradiction
      exact ⟨s,by omega,m,u,fun j d g => b j d (by omega)⟩

theorem report (f : Nat → Bool) (t : Nat) : fires f t=true ↔ alarm f t := by
  simp only [fires,Bool.and_eq_true,decide_eq_true_eq,lastHigh,alarm]
  exact ⟨fun h => ⟨h.2,h.1.2,h.1.1⟩,fun h => ⟨⟨h.2.2,h.2.1⟩,h.1⟩⟩

theorem resultAt (p : CTS.Program) (w : List Bool) (cut : Nat) :
    (∃t,cut<t ∧ fires (signal p ((Queue.code p).row w)) t=true) ↔
      Halts CTS.next CTS.halted (CTS.initial p w) := by
  simp only [report,exactAt]

theorem cm2 (p : Two.CM.Table) (c : Two.CM.State) (cut : Nat) :
    let X := Fixed.encoding.row (Fixed.input (Two.CM.program p) (Two.CM.start p c))
    (∃t,cut<t ∧ fires (signal Fixed.source X) t=true) ↔ Two.CM.Terminates p c :=
  (resultAt Fixed.source _ cut).trans ((Fixed.correct (Two.CM.program p) (Two.CM.start p c)).trans
    ((Two.CM.correct p c).trans (Two.CM.partialRun p c)))

theorem twinCM (p : Two.CM.Table) (c : Two.CM.State) (cut : Nat) :
    let X := Twin.Fixed.row (Two.CM.program p) (Two.CM.start p c)
    (∃t,cut<t ∧ fires (signal Twin.Fixed.program X) t=true) ↔ Two.CM.Terminates p c :=
  (resultAt Twin.Fixed.program _ cut).trans
    ((Twin.Fixed.correct (Two.CM.program p) (Two.CM.start p c)).trans
      ((Two.CM.correct p c).trans (Two.CM.partialRun p c)))

end Rule30.TrackPairRead.Serial
