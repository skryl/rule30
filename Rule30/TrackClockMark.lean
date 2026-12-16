import Rule30.TrackClockGap

namespace Rule30.TrackClock

open DoubleRelay.Bobbin.Track
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass.Queue
open HiddenTile.Ivy.Fifo (Word line config cursor)
open ForwardLoom.Spur
set_option Elab.async false

variable {p : CTS.Program} {w P : Word} {k i j t n a b : Nat}

/-- A sufficient property of a current source state. It has no
role in the timing-only test, which reads neither tape nor phase. -/
def marked (x : CTS.Config p) :=
  x.tape.head?=some true ∧ accepts (1+body (p.rules x.phase))

theorem qualifies (g : marked (config p w k)) :
    accepts (gap (strobes p w) k) := by
  have e : line p w k≠[] := by
    intro r
    have u := g.1
    change (line p w k).head?=_ at u
    rw [r] at u
    contradiction
  have l : heads p w k=true := by
    obtain ⟨b,v,h⟩ := List.exists_cons_of_ne_nil e
    have u := g.1
    change (line p w k).head?=_ at u
    rw [h] at u
    rw [heads,h]
    exact Option.some.inj u
  have ph : phase p (3*k)=(config p w k).phase := by
    rw [HiddenTile.Ivy.Fifo.phase e]
    apply Fin.ext
    change 3*k/3%p.size=k%p.size
    rw [show 3*k/3=k by omega]
  rw [launchGap e,panelScale,l,accepts,modHigh,ph]
  exact g.2

theorem warning (P : Word) : marked (Timing.warning P) := by
  refine ⟨rfl,?_⟩
  change accepts (1+body [true,false,false,false,false,false,false,false])
  unfold accepts
  decide


theorem closed (P : Word) : marked (closing P) := by
  refine ⟨rfl,?_⟩
  change accepts (1+body [false,false,true,false,false,false,false,false,false,false,false,false])
  unfold accepts
  decide

theorem finalPulse (P : Word) : marked (pulse P) := by
  refine ⟨rfl,?_⟩
  change accepts (1+body [])
  unfold accepts
  decide

def stream (P w : Word) := strobes (Shape.table P) (Weave.input w)

theorem triggered (e : iterateSource CTS.next (boundary P w) j=Timing.warning P) :
    hit (stream P w) j := by
  unfold hit stream
  refine ⟨qualifies ?_,qualifies ?_,qualifies ?_⟩
  · change marked (iterateSource CTS.next (boundary P w) j)
    rw [e]
    exact warning P
  · change marked (iterateSource CTS.next (boundary P w) (j+10))
    rw [Code.plus,e,Timing.warn10]
    exact closed P
  change marked (iterateSource CTS.next (boundary P w) (j+20))
  rw [Code.plus,e,show (20:Nat)=10+10 by rfl,Code.plus,Timing.warn10,Timing.singleton10]
  exact finalPulse P


end Rule30.TrackClock
