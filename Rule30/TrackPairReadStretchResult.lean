import Rule30.TrackPairReadStretchClock

/-! The clock-sized schedule at ordinary Rule 30 ticks.
The only input to the finite control is the value at the indicated site. -/
namespace Rule30.TrackPairRead.Stretch
open Rotor.Front.Pair.Compass
open Queue (panel)
open Pulse (Word)
open Four (stride hit)
open Four.State (armed)
set_option Elab.async false

def path (p : CTS.Program) (t : Nat) : Int :=
  let u := (t+3)/Four.stride p
  let j := (t+3)%Four.stride p
  if j=3 then address p u+t else Four.fixed p (Four.word (u%3) false j)+t

def wire (p : CTS.Program) (x : Row) (t : Nat) := run x t (path p t)
def rings (p : CTS.Program) (x : Row) := Four.hit Four.State.armed (wire p x)

theorem same (p : CTS.Program) (w : Word) :
    wire p ((Queue.code p).row w)=Four.stream (Four.stride p) (signal p ((Queue.code p).row w)) := by
  funext t
  simp only [wire,path,Four.stream,Four.full]
  split
  · rename_i e
    have a := Nat.div_add_mod (t+3) (Four.stride p)
    rw [e] at a
    have v : Four.stride p*((t+3)/Four.stride p)=t := by omega
    rw [Four.word,if_pos e]
    change run _ t _=run _ (Four.stride p*((t+3)/Four.stride p))
      (address p ((t+3)/Four.stride p)+↑(Four.stride p*((t+3)/Four.stride p)))
    rw [v]
  rename_i e
  rw [Four.edge,Four.word,Four.word,if_neg e,if_neg e]

theorem realTick (p : CTS.Program) (w : Word) (t : Nat) :
    rings p ((Queue.code p).row w) t=true ↔
      ∃u,t=Four.stride p*u ∧ Serial.fires (signal p ((Queue.code p).row w)) u=true := by
  rw [rings,same,Four.coincidence _ (Four.enough p)]

theorem onData (p : CTS.Program) (x : Row) (t : Nat) (h : rings p x t=true) :
    run x t (path p t)=true := (Bool.and_eq_true _ _).mp h |>.2


theorem atTick (p : CTS.Program) (w : Word) (t : Nat) :
    rings p ((Queue.code p).row w) t=true ↔
      ∃u,t=stride p*time p u ∧ Serial.fires (Short.signal p ((Queue.code p).row w)) u=true := by
  rw [realTick]
  constructor
  · rintro ⟨v,rfl,h⟩
    obtain ⟨u,rfl,g⟩ := (reports ..).mp h
    exact ⟨u,rfl,g⟩
  rintro ⟨u,rfl,h⟩
  exact ⟨_,rfl,(reports ..).mpr ⟨u,rfl,h⟩⟩

def deadline (p : CTS.Program) (n : Nat) := stride p*time p (Short.deadline (panel p) n)

theorem timed (p : CTS.Program) (w : Word) (n : Nat) :
    (∃t,t<deadline p n ∧ rings p ((Queue.code p).row w) t=true) ↔
      ∃k,k≤n ∧ CTS.halted (iterateSource CTS.next (CTS.initial p w) k) := by
  rw [←Short.byDate,deadline]
  constructor
  · rintro ⟨t,h,g⟩
    obtain ⟨u,rfl,f⟩ := (atTick ..).mp g
    exact ⟨u,(order ..).mp (Nat.lt_of_mul_lt_mul_left h),f⟩
  rintro ⟨u,h,f⟩
  have e := Four.enough p
  exact ⟨stride p*time p u,Nat.mul_lt_mul_of_pos_left (strict p h) (by omega),(atTick ..).mpr ⟨u,rfl,f⟩⟩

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
    exact (Short.late p w 0).mp ⟨u,u0,f⟩
  intro g
  obtain ⟨u,h,f⟩ := (Short.late p w cut).mpr g
  have e := Four.enough p
  exact ⟨stride p*time p u,Nat.lt_of_lt_of_le h (Nat.le_trans (after p u)
      (Nat.le_mul_of_pos_left _ (by omega))),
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

end Rule30.TrackPairRead.Stretch
