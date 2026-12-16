import Rule30.TrackSyncReduce

/-! Eighty raw commands after reduction.
The fresh X0 is the phase-four singleton from the physical
terminal chain. The other branch has a low first bit. -/
namespace Rule30.TrackSync
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Tower.Sentry.Canal
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open TrackBeacon (Word tip queue)
set_option Elab.async false
set_option maxRecDepth 5500

set_option maxHeartbeats 1300000

def words : Bool → Word
  | false => true::List.replicate 7 false
  | true => false::false::true::List.replicate 9 false ++ Weave.input payload

theorem residue (b : Bool) :
    (iterateSource CTS.next (Weave.start (machine payload).compile (true,trimmed b)) 80).tape=
      words b := by
  cases b <;> decide +kernel

theorem late :
    iterateSource CTS.next (Weave.start (machine payload).compile (true,trimmed false)) 70=
      Timing.warning payload := by
  rfl

theorem bit (b : Bool) : (words b).head?=some (!b) := by cases b <;> rfl

variable {h : Nat} {w : Word} {b : Bool}

theorem Good.output (g : Good h w b) :
    queue payload w (index h)=words b := by
  change (iterateSource CTS.next (boundary payload w) (index h)).tape=_
  rw [index,Code.plus,g.reduced,residue]

theorem Good.reached (g : Good h w b) :
    (queue payload w (index h)).head?=some (!b) := by
  rw [g.output,bit]

theorem Good.live (g : Good h w b) (j : Nat) (e : j≤index h) :
    queue payload w j≠[] := by
  intro z
  have d := g.reached
  have f : queue payload w (index h)=[] := by
    change (iterateSource CTS.next (boundary payload w) (index h)).tape=[]
    rw [show index h=j+(index h-j) by omega,Code.plus]
    exact Timing.sticky z _
  rw [f] at d;cases d

theorem Good.finish (g : Good h w false) :
    iterateSource CTS.next (boundary payload w) (lead h+70)=Timing.warning payload ∧
    iterateSource CTS.next (boundary payload w) (index h)=closing payload ∧
    Ends (boundary payload w) (40*size h) := by
  have e : iterateSource CTS.next (boundary payload w) (lead h+70)=Timing.warning payload := by
    rw [Code.plus,g.reduced,late]
  have f : iterateSource CTS.next (boundary payload w) (index h)=closing payload := by
    rw [show index h=lead h+70+10 by unfold index;omega,Code.plus,e,Timing.warn10];rfl
  refine ⟨e,f,?_⟩
  rw [←(count h).2]
  exact (closing_ends (P:=payload) (by decide)).earlier f (by decide)

end Rule30.TrackSync
