import Rule30.BobbinLoopRead

/-!
Only the local record feeds this stationary controller. Even
replacing the entire half-line strictly east of 5533 at a test
leaves every later six-site register return and alarm unchanged.
-/
namespace Rule30.ForwardLoom.Bobbin.Loop
open HiddenTile.Ivy.Fifo (Word)
open HiddenTile.Ivy.Bud (Stored check)
open HiddenTile.Holly
open HiddenTile.Holly.Home
open HiddenTile.Holly.Home.Four
open HiddenTile.Holly.Home.Four.Station
open HiddenTile.Fir (view)
open Recurrent (frame frame_add)
open Rule30.Packet (Has evolve)
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 1400000

def Agrees (z w : Row) := ∀ i : Int,i≤5533 → z i=w i

variable {x y z w : Row} {n : Nat} {i : Value} {a b : Bool}

theorem Agrees.reset (h : Agrees z w)
    (g : Station.Ready (run w 5523) repeatN n i) :
    Station.Ready (run z 5523) repeatN n i := by
  have e (j : Int) (l : j≤10) : run z 5523 j=run w 5523 j :=
    light_cone (fun r _ u => h r (by omega))
  constructor
  · intro j l
    rw [e j (by omega)]
    exact g.base j l
  intro j hj
  have u : width (entry i)≤11 := (by decide : ∀ d : Value,width (entry d)≤11) _
  rw [e _ (by omega)]
  exact g.word j hj

theorem Agrees.alarm (h : Agrees z w)
    (g : Station.Ready (run w 5523) repeatN n i) (t : Nat) :
    detector.fires (run z t) ↔ detector.fires (run w t) := by
  rw [observe (h.reset g) (by decide),observe g (by decide)]

theorem Agrees.window (h : Agrees z w)
    (g : Station.Ready (run w 5523) repeatN n i) (k : Nat) :
    Loop.window (run z (period*(k+1)-1))=Loop.window (run w (period*(k+1)-1)) := by
  have r := launch ((h.reset g).after k).round
  have s := launch (g.after k).round
  have l : 29≤Four.span (Ring.code (items (state (maps repeatN) n i k))) :=
    (by decide +kernel : ∀ j : Nibble,29≤Four.span j) _
  have e (u : Row) : early (orbit (run u 5523) k)=run u (period*(k+1)-1) := by
    rw [early,orbit,←run_add,←run_add]
    apply congrArg (run u)
    unfold period;omega
  have d (j : Int) (a : 2558≤j) (b : j≤2563) :
      run z (period*(k+1)-1) j=run w (period*(k+1)-1) j := by
    have f := (r (j-2532).toNat (by omega)).symm.trans (s _ (by omega))
    rw [e,e,show (2532:Int)+↑(j-2532).toNat=j by omega] at f
    exact f
  rw [Loop.window,Loop.window,d _ (by decide) (by decide),d _ (by decide) (by decide),
    d _ (by decide) (by decide),d _ (by decide) (by decide),
    d _ (by decide) (by decide),d _ (by decide) (by decide)]

theorem shield (k : Nat) (h : Agrees z (bridge (home k) a b)) :
    (∀ t,detector.fires (run z t) ↔ b=true ∧ ∃ j,t=6488+period*j) ∧
    ∀ r,window (run z (period*(r+1)-1))=
      window (run (bridge (home k) a b) (period*(r+1)-1)) := by
  have g := backToRing b (holds k) a
  exact ⟨fun t => (h.alarm g t).trans (controlled (holds k) a b t),h.window g⟩

end Rule30.ForwardLoom.Bobbin.Loop
