import Rule30.TrackFlagWalkRegister

/-! Exact all-tick reports on both fixed universal interpreters.
The reader moves at velocity zero or one. The site is independent
of the input and all readings. -/
namespace Rule30.TrackFlag.Walk
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Glide (Starts firstRule)
open DoubleRelay.Bobbin.Track
set_option Elab.async false
set_option maxHeartbeats 2400000

variable {p : CTS.Program} {t e : Nat} {w : Word}

theorem only (h : alarm p ((Queue.code p).row w) t=true) :
    ∃e,valid p e ∧ wins p w e ∧ t=finish p e := by
  simp only [alarm,Bool.and_eq_true,interval] at h
  obtain ⟨⟨⟨s,l,k,b⟩,v⟩,y⟩ := h
  obtain ⟨e,g,rfl⟩ := licensed k
  have u : t≤finish p e := by
    by_cases z : finish p e<t
    · have a : clear ((Queue.code p).row w) (date p e) (ray e) (duration e) :=
        blankInterval.mp fun j f m => b j f (by omega)
      have f := reached a
      rw [b (finish p e) (Nat.le_add_right ..) z] at f
      contradiction
    omega
  have f : t=finish p e := by
    by_cases z : t<finish p e
    · have d := (sound y).2
      rw [passes l z] at d
      contradiction
    omega
  rw [f] at b
  exact ⟨e,g,recognized g (blankInterval.mp b),f⟩

theorem occurs (a : Starts p) (g : valid p e) (h : wins p w e) :
    alarm p ((Queue.code p).row w) (finish p e)=true := by
  have z := (triangle ..).mp ((result g).mpr h)
  simp only [alarm,Bool.and_eq_true,interval]
  exact ⟨⟨⟨date p e,by unfold finish duration;omega,unlock a g h,blankInterval.mpr z⟩,
    reached z⟩,endSeen g h⟩

theorem atTick (a : Starts p) (w : Word) (t : Nat) :
    alarm p ((Queue.code p).row w) t=true ↔
    ∃e,valid p e ∧ wins p w e ∧ t=finish p e := by
  refine ⟨only,?_⟩
  rintro ⟨e,g,h,rfl⟩
  exact occurs a g h

theorem tail (a : Starts p) (w : Word) (cut : Nat) :
    (∃t,cut<t ∧ alarm p ((Queue.code p).row w) t=true) ↔
      Halts CTS.next CTS.halted (CTS.initial p w) := by
  rw [←TrackPairRead.stopWord]
  constructor
  · rintro ⟨t,_,h⟩
    obtain ⟨e,_,m,_⟩ := only h
    exact ⟨plan p e,m⟩
  rintro ⟨h,f⟩
  change h=w++TrackPairRead.written p h at f
  have g := congrArg List.length f
  rw [List.length_append] at g
  obtain ⟨e,l,b,y⟩ := late p h cut (by omega)
  refine ⟨finish p e,by unfold finish;omega,occurs a b ?_⟩
  rwa [wins,y]

theorem cm2 (p : Two.CM.Table) (s : Two.CM.State) (cut : Nat) :
    let x := Fixed.encoding.row (Fixed.input (Two.CM.program p) (Two.CM.start p s))
    (∃t,cut<t ∧ alarm Fixed.source x t=true) ↔ Two.CM.Terminates p s :=
  (tail (firstRule Fixed.P) _ cut).trans
    ((Fixed.correct (Two.CM.program p) (Two.CM.start p s)).trans
      ((Two.CM.correct p s).trans (Two.CM.partialRun p s)))

theorem twinCM (p : Two.CM.Table) (s : Two.CM.State) (cut : Nat) :
    let x := Twin.Fixed.row (Two.CM.program p) (Two.CM.start p s)
    (∃t,cut<t ∧ alarm Twin.Fixed.program x t=true) ↔ Two.CM.Terminates p s :=
  (tail (firstRule Twin.Fixed.P) _ cut).trans
    ((Twin.Fixed.correct (Two.CM.program p) (Two.CM.start p s)).trans
      ((Two.CM.correct p s).trans (Two.CM.partialRun p s)))

end Rule30.TrackFlag.Walk
