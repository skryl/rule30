import Rule30.TrackPairReadSingleClose

/-! A temporal regular language on one raw observation per tick.
The reported time includes the last two low samples. -/
namespace Rule30.TrackPairRead.Single
open Rotor.Front.Pair.Compass
open Pulse (Word)
open TrackFlag.Walk (date valid wins plan)
open TrackFlag.Glide (firstRule)
set_option Elab.async false
set_option maxHeartbeats 2300000

variable {p : CTS.Program} {e : Nat} {w : Word}

def alarm (f : Nat → Bool) (t : Nat) := 2≤t ∧ report f (t-2)

theorem accepts (a : Begins p) (g : valid p e) (h : wins p w e)
    (v : tape p w e (ray p e)=true) :
    alarm (view p ((Queue.code p).row w)) (finish p e+3) := by
  have b := room p e
  have d := big g
  have f : finish p e=date p e+span p e := rfl
  unfold span at f
  have u := openMark a g h v
  rw [alarm,show finish p e+3-2=finish p e+1 by omega]
  refine ⟨by omega,closeMark a g h,date p e-2,u,by omega,by omega,?_⟩
  intro t l k
  by_cases z : date p e≤t
  · exact quiet g h t z (by omega)
  rw [show t=date p e-2+1 by omega]
  exact u.2.2.2.2.1

theorem tail (a : Begins p) (w : Word) (cut : Nat) :
    (∃t,cut<t ∧ alarm (view p ((Queue.code p).row w)) t) ↔
      Halts CTS.next CTS.halted (CTS.initial p w) := by
  rw [←stopWord]
  constructor
  · rintro ⟨t,_,_,b⟩
    obtain ⟨e,_,y,_⟩ := exact a b
    exact ⟨plan p e,y⟩
  rintro ⟨h,b⟩
  change h=w++written p h at b
  have z := congrArg List.length b
  rw [List.length_append] at z
  obtain ⟨e,_,g,l⟩ := later p h cut 0 (by omega) (by decide)
  have u : wins p w e := by rw [wins,l.1];exact b
  obtain ⟨i,d,v⟩ := first a g u
  obtain ⟨f,k,r,s,t⟩ := later p h cut i (by omega) d
  have y : wins p w f := by rw [wins,s];exact b
  have high : tape p w f (-8-↑(phase p f))=true := by
    rw [t,←shared g u r y _ (by omega)]
    exact v
  exact ⟨_,by unfold finish;omega,accepts a r y (aligned a r y high)⟩

open DoubleRelay.Bobbin.Track

theorem cm2 (p : Two.CM.Table) (s : Two.CM.State) (cut : Nat) :
    let x := Fixed.encoding.row (Fixed.input (Two.CM.program p) (Two.CM.start p s))
    (∃t,cut<t ∧ alarm (view Fixed.source x) t) ↔ Two.CM.Terminates p s :=
  (tail (begins (firstRule Fixed.P)) _ cut).trans
    ((Fixed.correct (Two.CM.program p) (Two.CM.start p s)).trans
      ((Two.CM.correct p s).trans (Two.CM.partialRun p s)))

theorem twinCM (p : Two.CM.Table) (s : Two.CM.State) (cut : Nat) :
    let x := Twin.Fixed.row (Two.CM.program p) (Two.CM.start p s)
    (∃t,cut<t ∧ alarm (view Twin.Fixed.program x) t) ↔ Two.CM.Terminates p s :=
  (tail (begins (firstRule Twin.Fixed.P)) _ cut).trans
    ((Twin.Fixed.correct (Two.CM.program p) (Two.CM.start p s)).trans
      ((Two.CM.correct p s).trans (Two.CM.partialRun p s)))

end Rule30.TrackPairRead.Single
