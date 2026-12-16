import Rule30.TrackPairReadShortClock

/-! The single-exponential schedule at ordinary Rule 30 ticks.
The only input to the finite control is the value at the indicated site. -/
namespace Rule30.TrackPairRead.Short
open Rotor.Front.Pair.Compass
open Queue (panel)
open Pulse (Word)
open Four (stride hit)
open Four.State (armed)
set_option Elab.async false

theorem onData (p : CTS.Program) (x : Row) (t : Nat) (h : rings p x t=true) :
    run x t (path p t)=true := (Bool.and_eq_true _ _).mp h |>.2

theorem timed (p : CTS.Program) (w : Word) (n : Nat) :
    (∃t,t<stride p*deadline (panel p) n ∧ rings p ((Queue.code p).row w) t=true) ↔
      ∃k,k≤n ∧ CTS.halted (iterateSource CTS.next (CTS.initial p w) k) := by
  rw [←byDate]
  constructor
  · rintro ⟨t,h,g⟩
    obtain ⟨u,rfl,f⟩ := (atTick ..).mp g
    exact ⟨u,Nat.lt_of_mul_lt_mul_left h,f⟩
  rintro ⟨u,h,f⟩
  have e := Four.enough p
  exact ⟨stride p*u,Nat.mul_lt_mul_of_pos_left h (by omega),(atTick ..).mpr ⟨u,rfl,f⟩⟩

theorem tail (p : CTS.Program) (w : Word) (cut : Nat) :
    (∃t,cut<t ∧ rings p ((Queue.code p).row w) t=true) ↔
      Halts CTS.next CTS.halted (CTS.initial p w) := by
  constructor
  · rintro ⟨t,_,g⟩
    obtain ⟨u,_,f⟩ := (atTick ..).mp g
    have u0 : 0<u := by
      by_cases k : u=0
      · subst u;simp [Serial.fires,Serial.armed] at f
      omega
    exact (late p w 0).mp ⟨u,u0,f⟩
  intro g
  obtain ⟨u,h,f⟩ := (late p w cut).mpr g
  have e := Four.enough p
  exact ⟨stride p*u,Nat.lt_of_lt_of_le h (Nat.le_mul_of_pos_left _ (by omega)),
    (atTick ..).mpr ⟨u,rfl,f⟩⟩

open DoubleRelay.Bobbin.Track

theorem cm2 (p : Two.CM.Table) (c : Two.CM.State) (cut : Nat) :
    let x := Fixed.encoding.row (Fixed.input (Two.CM.program p) (Two.CM.start p c))
    (∃t,cut<t ∧ hit armed (fun u => run x u (path Fixed.source u)) t=true) ↔
      Two.CM.Terminates p c :=
  (tail Fixed.source _ cut).trans ((Fixed.correct (Two.CM.program p) (Two.CM.start p c)).trans
    ((Two.CM.correct p c).trans (Two.CM.partialRun p c)))

theorem twinCM (p : Two.CM.Table) (c : Two.CM.State) (cut : Nat) :
    let x := Twin.Fixed.row (Two.CM.program p) (Two.CM.start p c)
    (∃t,cut<t ∧ hit armed (fun u => run x u (path Twin.Fixed.program u)) t=true) ↔
      Two.CM.Terminates p c :=
  (tail Twin.Fixed.program _ cut).trans
    ((Twin.Fixed.correct (Two.CM.program p) (Two.CM.start p c)).trans
      ((Two.CM.correct p c).trans (Two.CM.partialRun p c)))

end Rule30.TrackPairRead.Short
