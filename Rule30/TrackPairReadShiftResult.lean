import Rule30.TrackPairReadShiftWalk

/-! On each accepted trial the observed pair is 01. Its high bit is
west of the right shift's entire support on every sufficiently late
report. The same calendar and same input do not suffice on a shift. -/
namespace Rule30.TrackPairRead.Shift
open Rotor.Front.Pair.Compass
open Pulse (Word)
open TrackFlag.Walk
open TrackFlag.Walk.Reader
open TrackFlag.Glide (Starts firstRule)
set_option Elab.async false
set_option maxHeartbeats 1800000

variable {p : CTS.Program} {w : Word} {t : Nat}

theorem bits (g : Starts p)
    (h : Reader.hit (input p ((Queue.code p).row w)) t=true) :
    let v := input p ((Queue.code p).row w) t
    v.left=false ∧ v.middle=true := by
  obtain ⟨e,f,b,rfl⟩ := (Reader.atTick g w t).mp h
  have y := empty f b
  have a : clear ((Queue.code p).row w) (date p e) (TrackFlag.Walk.ray e) (duration e) :=
    (triangle ..).mp ((TrackFlag.Walk.result f).mpr b)
  rw [Reader.sample]
  dsimp only
  rw [(finalView p e _).1,(finalView p e _).2,crest a (marker p w e),
    TrackFlag.Walk.before (fun i l u => y i l (by unfold TrackFlag.Walk.ray depth at u;omega))]
  exact ⟨rfl,rfl⟩

def different (p : CTS.Program) (w : Word) (t : Nat) :=
  let x := (Queue.code p).row w
  Reader.hit (input p x) t=true ∧
  (input p x t).left=false ∧ (input p x t).middle=true ∧
  (passive p x t).middle=false ∧ Reader.hit (passive p x) t=false ∧
  address p t+2<Queue.start p w+↑t

theorem separate (g : Starts p) (w : Word) (cut : Nat) :
    (∃t,cut<t ∧ different p w t) ↔ Halts CTS.next CTS.halted (CTS.initial p w) := by
  constructor
  · rintro ⟨t,b,h⟩
    exact (TrackFlag.Walk.tail g w cut).mp ⟨_,b,(Reader.reports ..).symm.trans h.1⟩
  intro h
  obtain ⟨t,l,k⟩ := (TrackFlag.Walk.tail g w (cut+limit p w)).mpr h
  have d : limit p w≤t := by omega
  have a := (Reader.reports ..).trans k
  obtain ⟨u,v⟩ := bits g a
  exact ⟨t,by omega,a,u,v,by rw [gone d],silent d,by have := left d;omega⟩

open DoubleRelay.Bobbin.Track

theorem cm2 (p : Two.CM.Table) (s : Two.CM.State) (cut : Nat) :
    let w := Fixed.input (Two.CM.program p) (Two.CM.start p s)
    (∃t,cut<t ∧ different Fixed.source w t) ↔ Two.CM.Terminates p s :=
  (separate (firstRule Fixed.P) _ cut).trans
    ((Fixed.correct (Two.CM.program p) (Two.CM.start p s)).trans
      ((Two.CM.correct p s).trans (Two.CM.partialRun p s)))

theorem twinCM (p : Two.CM.Table) (s : Two.CM.State) (cut : Nat) :
    let w := Twin.Fixed.seed (Two.CM.program p) (Two.CM.start p s)
    (∃t,cut<t ∧ different Twin.Fixed.program w t) ↔ Two.CM.Terminates p s :=
  (separate (firstRule Twin.Fixed.P) _ cut).trans
    ((Twin.Fixed.correct (Two.CM.program p) (Two.CM.start p s)).trans
      ((Two.CM.correct p s).trans (Two.CM.partialRun p s)))

end Rule30.TrackPairRead.Shift
