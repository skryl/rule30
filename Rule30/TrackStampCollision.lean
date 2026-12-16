import Rule30.TrackStampRaw

/-! Exact collisions show why the retry multiplier matters.
All three examples use genuine commands after all initial bits
were consumed. -/
namespace Rule30.TrackStamp
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Tower.Sentry.Canal
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open TrackBeacon (Word tip queue)
set_option Elab.async false
set_option maxRecDepth 5500


def program (v : Word) : CTS.Program := ⟨1,by decide,fun _ => v⟩
def one := program [true]
def expand (b : Bool) := program [true,b]

theorem short : Visit one [true] 1 true [] := ⟨by decide,rfl⟩
theorem long : Visit one [true,false] 2 true [] := ⟨by decide,rfl⟩
theorem again : Visit one [true] 2 true [] := ⟨by decide,rfl⟩
theorem pair (b : Bool) : Visit (expand b) [true] 1 true [b] := ⟨by decide,rfl⟩

theorem inputAlias :
    probe one [true] 1 13=473 ∧ probe one [true,false] 2 0=473 ∧
    unpack 473=[true,false] := ⟨rfl,rfl,long.twice 0⟩

theorem rankAlias :
    probe one [true] 1 (2*7)=505 ∧ probe one [true] 2 0=505 ∧
    extract 505=([true],2,[true]) := ⟨rfl,rfl,again.first⟩

theorem tailAlias :
    probe (expand false) [true] 1 (4*1)=441 ∧ probe (expand true) [true] 1 0=441 ∧
    extract 441=([true],1,[true,true]) := ⟨rfl,rfl,(pair true).first⟩

theorem inputPhysical (c a : Clock) (h : c.E=7) (g : a.E=39) :
    sample c 473 1=sample c 57 1 ∧ sample c 473 1=sample a 473 2 ∧ sample a 473 2=false := by
  have i := short.signal c h 13
  have j := short.signal c h 0
  have k := long.signal a g 0
  rw [inputAlias.1] at i
  rw [inputAlias.2.1] at k
  rw [show probe one [true] 1 0=57 from rfl] at j
  exact ⟨i.trans j.symm,i.trans k.symm,k⟩

end Rule30.TrackStamp
