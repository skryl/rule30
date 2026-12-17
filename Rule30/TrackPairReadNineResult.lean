import Rule30.TrackPairReadNineClose

/-! Every successfully aligned history gives a report, on the
last of the two low ticks following its closing high. -/
namespace Rule30.TrackPairRead.Nine
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Single (span depth finish Begins tape mark later shared aligned)
open TrackFlag.Walk (date valid wins plan)
set_option Elab.async false
set_option maxHeartbeats 2300000

variable {p : CTS.Program} {e : Nat} {w : Word}

def alarm (f : Nat → Bool) (t : Nat) := 2≤t ∧ report f (t-2)

theorem accepts (a : Begins p) (g : valid p e) (h : wins p w e)
    (v : tape p w e (Single.ray p e)=true) :
    alarm (view p ((Queue.code p).row w)) (finish p e+1) := by
  have b := room p e
  have f : date p e+6≤finish p e := by unfold finish span;omega
  have u := openMark a g h v
  rw [alarm,show finish p e+1-2=finish p e-1 by omega]
  refine ⟨by omega,closeMark a g h,date p e-2,u,by omega,?_⟩
  intro t l k
  by_cases z : date p e≤t
  · exact quiet g h z (by omega)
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
  obtain ⟨i,d,v⟩ := Single.first a g u
  obtain ⟨f,k,r,s,t⟩ := later p h cut i (by omega) d
  have y : wins p w f := by rw [wins,s];exact b
  have high : tape p w f (-8-↑(Single.phase p f))=true := by
    rw [t,←shared g u r y _ (by omega)]
    exact v
  exact ⟨_,by unfold finish;omega,accepts a r y (aligned a r y high)⟩

end Rule30.TrackPairRead.Nine
