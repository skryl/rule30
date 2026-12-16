import Rule30.FlareBeamVeto
import Rule30.TrackLandingBeam
import Rule30.TransitStrideTriple

/-! The no-triple-doubling law gives five blanks even on the initial command. Every two extra powers of two buy three additional free rays. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Beam
open Center (word_bit)
open Center.Reverse (short crop)
open Center.Reverse renaming word → wrd
open DoubleRelay.Bobbin.Track
set_option Elab.async false
variable {x y : Row} {t u n m i j k r : Nat} {a : Int} {b : Bool}

open HiddenTile.Ivy.Fifo (Word)
open TrackLanding (Slot)
variable {P w : Word} {H : Prop} {s : Slot}

open HeadContact (Train)
open Transit.Stride (Repeat)

theorem beyond (e : Train) (u : e.period%2=0) (j : Nat) :
    3*(j/2)+j%2<e.distance j := by
  have r : Repeat e.seed e.period e.site := e.ready
  have p := r.stride u (j/2)
  rw [show 4^(j/2)*e.period=e.period*2^(2*(j/2)) by
    rw [Nat.pow_mul,Nat.mul_comm]] at p
  have z : Repeat e.seed (e.period*2^j) (e.site-↑(3*(j/2)+j%2:Nat)) := by
    by_cases l : j%2=0
    · rw [show e.site-↑(3*(j/2)+j%2:Nat)=e.site-3*↑(j/2) by omega]
      rwa [show 2*(j/2)=j by omega] at p
    have s := p.twice
    rw [←Nat.mul_two] at s
    rw [show e.site-↑(3*(j/2)+j%2:Nat)=e.site-3*↑(j/2)-1 by omega]
    rwa [show e.period*2^j=e.period*2^(2*(j/2))*2 by
      conv => lhs;rw [show j=2*(j/2)+1 by omega,Nat.pow_succ,←Nat.mul_assoc]]
  have v := e.value j 1
  rw [Nat.mul_one,HeadContact.Train.phase] at v
  by_cases a : 3*(j/2)+j%2<e.distance j
  · exact a
  have m := (e.bounds j).1
  rw [z _ (by unfold HeadContact.Train.ray;omega),e.start.2 _ (by unfold HeadContact.Train.ray;omega)] at v
  contradiction

theorem margin (P w : Word) (i : Nat) :
    3*((5+3*i)/2)+(5+3*i)%2<TrackUniform.offset P w i := by
  let g := TrackUniform.gate P w
  have e : g.e.period%2=0 := by
    change (2*2^((TrackOrigin.tag (Latch.table P) (TrackUniform.pack w)).length+2-3))%2=0
    omega
  rw [show 5+3*i=4+(3*i+1) by omega]
  exact beyond g.e e _

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Beam
