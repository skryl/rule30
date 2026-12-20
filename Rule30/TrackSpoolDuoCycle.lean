import Rule30.TrackSpoolDuoEast

/-! Exact one- and two-command interfaces for a fresh physical
board. The output is packed with a usable first symbol. No
autonomous reinstallation is assumed. -/
namespace Rule30.TrackSpool.Duo
open DoubleRelay.Bobbin Track
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 240000

variable {α : Type} (a : Alphabet α) (c : Controller α)

def pops (P : Word) (f : Nat → Word) (k : Nat) :=
  cost P (f 0) + if k=2 then cost P (f 1) else 0

def Reached (w : List α) (f : Nat → Word) (k : Nat) :=
  let P := a.program c
  f 0=a.input c w ∧
    iterateSource CTS.next (Switch.source P (f 0)) (pops P f k)=Switch.source P (f k) ∧
    Forecast.Front a c (iterateSource (Track.step c) w k) (f k)

variable (ne : ∀x b,c.kind x≠.halt → c.output b x≠[])
  {w : List α} {x : Row} {z : Int}

include ne

theorem atOne (d : Installed a c x z (frame w)) (safe : Weave.Counter.Safe c w)
    (l : Track.kind c w≠.halt) : Reached a c w (observed a c x z (frame w).length) 1 := by
  have h : w≠[] := by intro k;subst w;exact l rfl
  have e : Ready c w := safe 0 h
  have b := startup a c ne z safe l
  have k : observed a c x z (frame w).length=shown a c z (frame w) := funext (d.start e)
  rw [k]
  refine ⟨b.1,?_,?_⟩
  · rw [pops,if_neg (by decide),Nat.add_zero,b.1];exact b.2.1
  obtain ⟨s,v,rfl⟩ := List.exists_cons_of_ne_nil h
  have g : shown a c z (frame (s::v)) 1=
      Herald.written (a.program c) (a.input c (s::v)) :=
    firstCommand a c ne z (Track.initial h) (by simp) e
  rw [g]
  exact Forecast.returns a c ne e (Forecast.load a c h) l

theorem atTwo (d : Installed a c x z (frame w)) (safe : Weave.Counter.Safe c w)
    (l : Track.kind c w≠.halt) (j : Track.kind c (Track.step c w)≠.halt) :
    Reached a c w (observed a c x z (frame w).length) 2 := by
  have h : w≠[] := by intro k;subst w;exact l rfl
  have e : Ready c w := safe 0 h
  have b := startup a c ne z safe l
  have k : observed a c x z (frame w).length=shown a c z (frame w) := funext (d.start e)
  have prev := atOne a c ne d safe l
  rw [k] at prev ⊢
  refine ⟨b.1,?_,?_⟩
  · rw [pops,if_pos rfl,b.1];exact b.2.2
  obtain ⟨s,v,rfl⟩ := List.exists_cons_of_ne_nil h
  have e' := readyNext a c ne (Track.initial h) e l safe
  have g : shown a c z (frame (s::v)) 2=
      Herald.written (a.program c) (shown a c z (frame (s::v)) 1) :=
    secondCommand a c ne z (Track.initial h) (by simp) e l e'
  rw [g]
  exact Forecast.returns a c ne e' prev.2.2 j

end Rule30.TrackSpool.Duo
