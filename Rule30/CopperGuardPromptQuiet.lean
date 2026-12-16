import Rule30.CopperGuardPromptEarly
import Rule30.DoubleRelayBobbinTrackRecurs
/-!
Every phase receives actual generated highs infinitely often on
live inputs. None produces a false Chime alarm. On halting inputs
there is no uniform limit on the number of generated commands
before the final high train.
-/
namespace Rule30.Copper.GuardPrompt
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

open Track.Fixed (source)

variable (x y : Nat)

theorem quiet (h : x≤y) {i : Nat} (l : i<8) (n : Nat) :
    ∃j, n+(tape x y).length≤j ∧ active x y (j+1) ∧
      (queue x y j).phase.val=i ∧ high x y j ∧ ¬aloud x y j := by
  have g := (Track.Fixed.recurs compare (start x y) l).mpr
    (mt (outcome x y).mp (Nat.not_lt.mpr h))
  obtain ⟨j,r,u,e⟩ := g (n+(tape x y).length)
  obtain ⟨z,a,_⟩ := escaping x y h
  refine ⟨j,r,a _,u,(light _ _ (a _)).mpr e,?_⟩
  rintro ⟨t,_,_,w⟩
  rw [z] at w
  exact Bool.noConfusion w

theorem unbounded (n : Nat) :
    ∃x y j, (tape x y).length+n<j ∧ active x y (j+1) ∧
      high x y j ∧ aloud x y j ∧ Track.Ends (startState x y) (j+30) := by
  have h : Halts CTS.next CTS.halted (startState (n+1) n) :=
    (Track.Fixed.correct compare _).mpr ((outcome _ _).mpr (Nat.lt_succ_self _))
  obtain ⟨j,d,e,q,_,_,f⟩ := lastThirty _ _ h
  obtain ⟨a,b⟩ := f j (by omega) (by omega)
  exact ⟨_,_,j,by omega,a,q,b,e⟩

end Rule30.Copper.GuardPrompt
