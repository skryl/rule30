import Rule30.FlareRepeatCausal

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Scrub
open Fast (Top Clock)
open Binary (age parse Move State)
open Focus.Path (live state)
open Ruler (frame)
open Pulse (Word)
set_option Elab.async false
open Repeat (loop tape date ongoing marked firstSteps)

/-- The installation with an early copy removed uses an ordinary initial
row. Its western end and program are the same for both data values. -/
def fuel (loss active : Bool) : Nat :=
  let x := if loss then 0x27d068b030a2643cbe710b5bcb4841f4627477be478
    else 0x260005c1cdcca43cbe710b5bcb4841f4627477be478
  if active then x else x ^^^ 2^166

def seed (l b : Bool) := Rounds.install 0 (fuel l b)
def code (l : Bool) := Rounds.code 0 (fun w => fuel l (w.head?.getD false))

variable (l b : Bool)

theorem prepared : (code l).row [b]=seed l b := Rounds.encoded ..

theorem activeInput : Copy.flip (seed l false) 175=seed l true :=
  Retry.toggle 0 (j:=166) (by cases l <;> decide +kernel)

theorem ready : Armed (seed l b) (site 0) :=
  Rounds.armed 0 (by cases l <;> cases b <;> decide +kernel)

theorem full : Top (seed l b) (site 0) (fuel l b) := Rounds.initial 0 _

def sender := Rounds.clock 0 (fuel l b) 0 169 (age 0 [b])
  ((full l b).returns (k:=169) (by cases l <;> cases b <;> decide +kernel))

theorem header : Binary.Loaded (sender l b) loop := by
  change (List.ofFn fun i : Fin (Fast.raw loop).length =>
    seed l b (site 0+↑(169:Nat)+↑i.val))=Fast.raw loop
  cases l <;> cases b <;> decide +kernel

theorem headRay : (sender l b).tap 1=175 :=
  (sender l b).locate ((full l b).higher 166) 1
    (by rw [show (sender l b).P=1 from rfl];cases l <;> cases b <;> decide +kernel)

theorem childRay : (sender l b).tap 2=174 :=
  (sender l b).locate ((full l b).higher 165) 2
    (by rw [show (sender l b).P=1 from rfl];cases l <;> cases b <;> decide +kernel)

theorem atDate (t : Nat) (i : Int) :
    (sender l b).row t i=run (seed l b) t (i+↑t) := by
  change frame (seed l b) (1*t) i=_
  rw [Nat.one_mul];rfl

theorem literal : (sender l b).row 0 ((sender l b).tap 1)=b ∧
    (sender l b).row 9 ((sender l b).tap 2)=(!b) := by
  rw [headRay,childRay,atDate,atDate]
  exact ⟨(by cases l <;> cases b <;> decide +kernel),
    ((full l b).run 9 165).trans (by cases l <;> cases b <;> decide +kernel)⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Scrub
