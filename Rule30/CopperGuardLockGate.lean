import Rule30.CopperGuardLockArrival

/-!
A single flip during the write can now silence the observer
permanently. In fact its first candidate moves just one tick.
The unedited simulation always follows ordinary Rule 30.
-/
namespace Rule30.Copper.GuardLock
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Fast (Clock raw)
open Queue.Binary (age body)
open Queue.Flare (Base gate terminal Socket same inspect)
open Queue.Flare.Mill (slide slideRun)
open CTS (Program)
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false
open Queue.Flare.Focus.Path (state live)
open Queue.Binary (elapsed Loaded Move parse)
open Queue.Flare.Focus (train)
open DoubleRelay.Bobbin
open GuardChime
open GuardPrompt (ray basis)
open GuardPier (Alarm FirstAlarm alert strip span pin place rank endAt post)

variable {p : Program} {w : Word} {i : Int} {d j k : Nat}

def opportunity (p : Program) (w : Word) (i : Int) (j : Nat) (s : Nat) :=
  place p w i s (ray p j)
def alternate (p : Program) (w : Word) (i : Int) (j s : Nat) :=
  trial (initial p w i j) (startup p j+s) (opportunity p w i j s)
def due (p : Program) (w : Word) (j d : Nat) := startup p j+(tick p w j+d)

theorem darkSide (p : Program) (w : Word) (j : Nat) (h : i≤0) :
    ¬Fires p (actual (initial p w i j)) :=
  (baseOffset (aligned p w i j)).quiet (by unfold startup;omega)
    (fun t z => GuardPier.silence p h _ ⟨t,z⟩)

theorem lightSide (f : GuardPier.Flight p w i j d) (e : i=↑(post p j k))
    (g : span p<tick p w j+d) :
    Verdict p (actual (initial p w i j)) (due p w j d)=some true ∧
      Fires p (actual (initial p w i j)) := by
  have b := alignedTime f e
  have y := (baseOffset (aligned p w i j)).fires
    (by unfold startup;omega) g f.first
  rw [b] at y
  exact ⟨y.1,y.2.mpr rfl⟩

theorem gate (f : GuardPier.Flight p w i j d) (e : i=↑(post p j k))
    (s : distance p (age 0 w)≤post p j k) (g : span p+14≤rank j)
    (a : 170≤rank j) (h : Write p w j)
    (u : tick p w (j+1)+span p≤tick p w j+d) :
    ∃r, testTime p w j≤r ∧ r≤testTime p w j+1 ∧
      tick p w j<r ∧ r<tick p w (j+1) ∧
      opportunity p w i j r+↑(tick p w j+d)=↑r ∧
      Verdict p (alternate p w i j r) (due p w j d+1)=some false ∧
      ¬Fires p (alternate p w i j r) := by
  have b := alignedTime f e
  have z := f.cross
  have r : opportunity p w i j (testTime p w j)+↑(tick p w j+d)=↑(testTime p w j) := by
    unfold opportunity pin place at *
    omega
  have m := inside h (show 0≤1 by decide)
  obtain ⟨q,l,v⟩ := choice f.first (warmed f e g s) (h.low a i) (by omega) r
  have t := inside h l
  refine ⟨testTime p w j+q,by omega,by omega,t.1,t.2,?_,?_⟩
  · unfold opportunity place at *
    omega
  have c := (trialOffset (aligned p w i j) _ _).fires
    (by unfold startup;omega) (by omega) v
  rw [show startup p j+(tick p w j+d+1)=due p w j d+1 by unfold due;omega,
    show place p w i (testTime p w j) (GuardPrompt.ray p j)+↑q=opportunity p w i j (testTime p w j+q)
      by unfold opportunity place;omega] at c
  have odd : (due p w j d+1)%2≠0 := by unfold due;omega
  exact ⟨by simpa only [alternate,decide_eq_false odd] using c.1,fun z => odd (c.2.mp z)⟩

end Rule30.Copper.GuardLock
