import Rule30.TrackPairReadSnapshotClock

/-! A growing width budget may grow arbitrarily slowly. Once a
witness fits, one fixed width is enough for all of its repetitions. -/
namespace Rule30.TrackPairRead.Snapshot
open Rotor.Front.Pair.Compass
open Queue (panel)
open Pulse (Word)
open TrackFlag.Walk (ticket ticketLe plan valid wins date epoch edge period spacious
  depth revisit)
open DoubleRelay.Bobbin.Track
set_option Elab.async false
set_option maxHeartbeats 2100000

def grows (cap : Nat → Nat) := ∀m,∃n,∀t,n≤t → m≤cap t

def small (t : Nat) := t.log2.log2

theorem slower : grows small := by
  intro m
  refine ⟨2^(2^m),?_⟩
  intro t l
  have b := Short.ascending (Short.ascending l)
  rw [Nat.log2_two_pow,Nat.log2_two_pow] at b
  exact b

variable {p : CTS.Program} {w : Word} {e f : Nat}

theorem repeatTrial (a : valid p e) (h : wins p w e) (r : base p f=base p e) :
    valid p f ∧ wins p w f := by
  unfold base at r
  have y : plan p f=plan p e := by rw [plan,plan,r]
  exact ⟨by rw [valid,y,r];exact a,by rw [wins,y];exact h⟩

theorem late (a : valid p e) (h : wins p w e) (cut : Nat) :
    ∃f,cut<date p f ∧ valid p f ∧ base p f=base p e ∧ wins p w f := by
  let z := Serial.label (panel p) (base p e)
  have y : base p e=Serial.base (panel p) z := a.1
  obtain ⟨k,l,_⟩ := Nine.nextSlot z (show 0<3 by decide) (e+cut)
  let f := revisit z 0 k
  have r : base p f=base p e := by
    rw [y]
    have b : base p e≤e := ticketLe _ _
    exact TrackFlag.Walk.returns (by decide : 0<3) (by omega)
  have b := repeatTrial a h r
  refine ⟨f,?_,b.1,r,b.2⟩
  have := spacious p f
  have := period p f
  change e+cut<f at l
  omega

theorem allTimes (p : CTS.Program) (w : Word) {cap : Nat → Nat} (g : grows cap) (cut : Nat) :
    (∃t,cut<t ∧ hit p ((Queue.code p).row w) (cap t) t=true) ↔
      Halts CTS.next CTS.halted (CTS.initial p w) := by
  rw [←stopWord]
  constructor
  · rintro ⟨t,_,a⟩
    obtain ⟨e,_,_,_,y⟩ := (atTick ..).mp a
    exact ⟨plan p e,y⟩
  rintro ⟨h,b⟩
  change h=w++written p h at b
  have z := congrArg List.length b
  rw [List.length_append] at z
  obtain ⟨e,_,a,l⟩ := TrackFlag.Walk.late p h 0 (by omega)
  have y : wins p w e := by rw [wins,l];exact b
  obtain ⟨n,r⟩ := g (depth (base p e))
  obtain ⟨f,v,i,j,k⟩ := late a y (cut+n)
  exact ⟨date p f,by omega,(atTick ..).mpr ⟨f,rfl,i,by rw [j];exact r _ (by omega),k⟩⟩

theorem fixed (p : Two.CM.Table) (s : Two.CM.State) {cap : Nat → Nat} (g : grows cap) (cut : Nat) :
    let x := Fixed.encoding.row (Fixed.input (Two.CM.program p) (Two.CM.start p s))
    (∃t,cut<t ∧ hit Fixed.source x (cap t) t=true) ↔ Two.CM.Terminates p s :=
  (allTimes _ _ g cut).trans
    ((Fixed.correct (Two.CM.program p) (Two.CM.start p s)).trans
      ((Two.CM.correct p s).trans (Two.CM.partialRun p s)))

theorem twin (p : Two.CM.Table) (s : Two.CM.State) {cap : Nat → Nat} (g : grows cap) (cut : Nat) :
    let x := Twin.Fixed.row (Two.CM.program p) (Two.CM.start p s)
    (∃t,cut<t ∧ hit Twin.Fixed.program x (cap t) t=true) ↔ Two.CM.Terminates p s :=
  (allTimes _ _ g cut).trans
    ((Twin.Fixed.correct (Two.CM.program p) (Two.CM.start p s)).trans
      ((Two.CM.correct p s).trans (Two.CM.partialRun p s)))

end Rule30.TrackPairRead.Snapshot
