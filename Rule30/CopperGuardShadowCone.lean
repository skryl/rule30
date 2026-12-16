import Rule30.CopperGuardShadowPin

/-!
On every sufficiently late command, the entire 24-site station
is identical up to a complete guaranteed reading after the edit.
The reading falls outside the future light cone of the head cell.
-/
namespace Rule30.Copper.GuardShadow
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
open GuardPrompt (site ray basis)

variable (p : Program) (w : Word) (r j : Nat)

theorem separated (h : live p w j) (l : w.length+3≤j) :
    ↑(scale p*2^j)+14<pin p w r j := by
  have b := launch p w r j h
  have c := Nat.mul_le_mul_left (scale p) (GuardPrompt.horizon w l)
  rw [Nat.mul_add] at c
  unfold pin distance at *
  omega

theorem blind (h : live p w j) (l : w.length+3≤j) (t : Nat) (u : t≤scale p*2^j) :
    readRow (run (edit p w r j) t)=
      readRow (run (origin p w r) (tick p w j+t)) := by
  have d := separated p w r j h l
  rw [run_add]
  funext i
  change run (edit p w r j) t (↑i.val-11)=run (original p w r j) t _
  apply light_cone
  intro k _ b
  rw [edit,Copper.flip,if_neg (by omega)]

theorem common (h : live p w (j+1)) (l : w.length+3≤j) (b : r<age 0 w) :
    ∃t, tick p w j+(t+11)<tick p w (j+1) ∧
      (↑(t+11:Nat):Int)+12<pin p w r j ∧
      flag (readRow (run (edit p w r j) t))=true ∧
      flag (readRow (run (origin p w r) (tick p w j+t)))=true := by
  have g : live p w j := fun i d => h i (by omega)
  obtain ⟨t,_,a,f⟩ := (inside _ _ _ _ g l).mpr b
  have z := GuardPrompt.spacing h
  have d := separated p w r j g l
  refine ⟨t,by omega,by omega,f,?_⟩
  rwa [←blind _ _ _ _ g l _ (by omega)]

open Track.Fixed (source)

theorem comparison (x y j : Nat) (h : active x y j) (v : Nat) :
    let z := Copper.flip (run (row x y) (atTime x y j)) (pin source (tape x y) (reference y) j)
    (∃t, flag (readRow (run (run z v) t))=true) ↔
      Halts CTS.next CTS.halted (GuardPrompt.startState x y) := by
  dsimp only
  rw [loaded_row]
  exact (survives source (tape x y) (reference y) j h v).trans
    ((ordered compare 0 y y x).trans ((outcome x y).symm.trans
      (Track.Fixed.correct compare (start x y)).symm))

end Rule30.Copper.GuardShadow
