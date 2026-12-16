import Rule30.TrackToggleResult
import Rule30.CopperCarillonTiming
import Rule30.TrackClockRepeat

namespace Rule30.TrackChorus
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State origin input
open TrackStripe (input edge depth origin raw Marker)
open TrackNative (delay rank)
open HiddenTile.Ivy.Fifo (line config)
open ForwardLoom.Spur (heads)
open TrackClock (gap accepts hit strobes reports)
open TrackStack (Cycle Aligned UnitState Boot tape)

variable {P : CTS.Program} {u : Word} {p : TrackStack.Bits}
  {s t k : Nat} {q r : UnitState P}

/-- Each arrival at a new active site, including the final empty visit. -/
inductive Visit (P : CTS.Program) (n : Nat) (p : TrackStack.Bits) :
    Nat → Nat → UnitState P → Prop
  | start : Visit P n p 0 0 (Boot P n)
  | next {k s t q r} (x : Visit P n p k s q) (g : Cycle p s q t r) :
      Visit P n p (k+1) t r

def Prior (P : CTS.Program) (u : Word) (k : Nat) :=
  ∀i,i<k → line P u i≠[]

theorem sourceStep (P : CTS.Program) (u : Word) (k : Nat) :
    config P u (k+1)=CTS.next (config P u k) := by
  rw [config,DoubleRelay.Bobbin.Code.plus];rfl

variable (h : u≠[])

include h in
theorem aligned (v : Visit P u.length (tape u) k s q) :
    Prior P u k ∧ Aligned u k s q (config P u k) := by
  induction v with
  | start => exact ⟨fun _ f => False.elim (by omega),TrackStack.init ..⟩
  | @next k s t q r x y ih =>
    have a := ih.2
    have l : ¬CTS.halted (config P u k) := by
      intro f
      have v := (TrackStack.empty a).mpr f;have := y.1;omega
    obtain ⟨_,_,g,e⟩ := TrackStack.step h a l
    obtain ⟨rfl,rfl⟩ := y.unique g
    refine ⟨?_,by rw [sourceStep];exact e⟩
    intro i z
    by_cases j : i=k
    · rw [j];exact l
    exact ih.1 i (by omega)

include h in
theorem reached (w : Prior P u k) : ∃s q,Visit P u.length (tape u) k s q := by
  induction k with
  | zero => exact ⟨_,_,.start⟩
  | succ k ih =>
    obtain ⟨s,q,f⟩ := ih (fun i z => w _ (by omega))
    obtain ⟨_,_,g,_⟩ := TrackStack.step h (aligned h f).2 (w k (by omega))
    exact ⟨_,_,.next f g⟩

end Rule30.TrackChorus
