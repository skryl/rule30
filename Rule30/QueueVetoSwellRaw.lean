import Rule30.QueueVetoSwellModified

/-! Recover the raw bit just before each optional toggle. These
equalities hold on the intervened trajectory, including the later
read when the changed first bit has moved its appointment. -/
namespace Rule30.QueueVeto.Swell
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open HiddenTile.Ivy.Fifo (Word line)
open Penta
open Penta.Needle (Counts Loaded Stamp View Key)
open Watched.Control.Motion.Vault (Ray.walk)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
open Rotor.Front.Pair.Compass.Queue.Flare.Tidepool (Guard guard neighborhood)
open Rotor.Front.Pair.Compass.Queue.Flare.Tidepool.Watch
  (Plan outside path flip word sensor switched good result First mark heard silence contact)
open Rule30.Penta.Match.Tide renaming Lane → TapeLane
open Rule30.TideKernel.Watch (tone mode)

theorem beforeFlip (x : Row) (u w : Bool) (k : Nat)
    (h : flip x (if u then some k else none) (6+↑k)=(w ^^ u)) :
    x (6+↑k)=w := by
  cases u
  · simpa [Tidepool.Watch.flip] using h
  simpa [Tidepool.Watch.flip] using h

variable (a b i j : Bool)

theorem firstEdit : plan a b i j 17=(if i then some 47 else none) :=
  by cases a <;> cases b <;> cases i <;> cases j <;> decide

theorem secondEdit :
    plan a b i j (1+due (a ^^ i))=
      (if j then some (30+due (a ^^ i)) else none) :=
  by cases a <;> cases b <;> cases i <;> cases j <;> decide

theorem rawA : Rule30.step (movie a b i j 16) 53=a := by
  have z := (replay a b i j).2.2.2.1
  rw [edited,show rank a b 1=36 from taps a b 1] at z
  change flip (Rule30.step (movie a b i j 16)) (plan a b i j 17) (6+↑(47:Nat))=_ at z
  rw [firstEdit] at z
  exact beforeFlip _ _ _ _ z

theorem rawB :
    Rule30.step (movie a b i j (due (a ^^ i))) (35+↑(1+due (a ^^ i):Nat))=b := by
  have z := (replay a b i j).2.2.2.2.2
  rw [edited,show rank a b 2=35 from taps a b 2,
    Nat.add_comm 1 (due (a ^^ i)),movie,path,←Nat.add_comm 1,secondEdit] at z
  rw [show (35:Int)+↑(1+due (a ^^ i):Nat)=6+↑(30+due (a ^^ i):Nat) by omega] at z ⊢
  exact beforeFlip _ _ _ _ z

theorem diagnostic :
    heard (column a b i j) ↔
      Halts CTS.next CTS.halted (second a b (a ^^ i) (b ^^ j)) :=
  (truth a b i j).trans (continuation _ _ _ _).symm

theorem dependsA :
    ¬heard (column a b a (!b)) ∧ heard (column a b (!a) (!b)) := by
  rw [truth,truth]
  cases a <;> cases b <;> decide

theorem dependsB :
    ¬heard (column a b a (!b)) ∧ heard (column a b a b) := by
  rw [truth,truth]
  cases a <;> cases b <;> decide

end Rule30.QueueVeto.Swell
