import Rule30.CompassQueueFlareGrowthEpoch

/-! One common polarity per depth, an actual tap flip, and a
total sound encoder using a fixed silent row off the family. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Growth
open Pulse (Word)
open Prefix (alarm)
open CTS (next)

def polarity (d : Nat) := Focus.sense (Focus.Path.seed program) (3*steps d)

theorem openAt (d : Nat) (b : Bool) :
    Key.Open (run (code.row (input d b)) (time d b)) (Focus.station (time d b)) (polarity d) := by
  rw [installed,polarity,←Focus.polarity _ (launch 0 (input d b))]
  exact Focus.opening ..

theorem tap (d : Nat) (b : Bool) :
    run (code.row (input d b)) (time d b) (place d b)=polarity d ↔ b=true := by
  have h : Key.begins (code.row (input d b)) := by
    rw [installed]
    exact Key.starting (Focus.Path.wall program (input d b) (steps d) (wait (input d b)))
  exact (Key.exact h (openAt d b)).symm.trans (observed d b).2.2.2.1

theorem diagnostic (d : Nat) (b : Bool) :
    rings (Copy.flip (run (code.row (input d b)) (time d b)) (place d b)) ↔ b=false := by
  rw [(observed d b).2.2.2.2.2,(observed d b).2.2.2.1]
  cases b <;> decide

def supported (w : Word) := w=input (index w) (sign w)
instance (w : Word) : Decidable (supported w) := by unfold supported;infer_instance

def fallback := Focus.code (Focus.Path.seed program) program
  (↑(Fast.raw program).length+2) (fun _ => 0)

def checked : Encoding where
  left := Rounds.left
  right := Watched.code.right
  start _ := site 0
  data w := if supported w then code.data w else fallback.data []

private theorem equalRows (f g : Encoding) (w v : Word)
    (l : f.left=g.left) (r : f.right=g.right) (s : f.start w=g.start v)
    (d : f.data w=g.data v) : f.row w=g.row v := by
  funext i
  rw [Encoding.row,Encoding.row,l,r,s,d]

theorem onFamily (d : Nat) (b : Bool) :
    checked.row (input d b)=code.row (input d b) := by
  have e : supported (input d b) := by
    rw [supported,(recovered d b).1,(recovered d b).2]
  exact equalRows checked code _ _ rfl rfl rfl (if_pos e)

theorem offFamily (w : Word) (h : ¬supported w) : ¬rings (checked.row w) := by
  have g : checked.row w=fallback.row [] := by
    exact equalRows checked fallback _ _ rfl rfl rfl (if_neg h)
  rw [g,fallback,Focus.Path.seed,Focus.encoded _ _ _ (Focus.room (Fast.raw program)),Focus.verdict]
  simp [Focus.batch]

theorem all (d : Nat) (b : Bool) :
    Halts next target.marked (begin (input d b)) ↔ alarm.eventually (checked.row (input d b)) := by
  rw [onFamily]
  exact correct d b

theorem safe (w : Word) (h : ¬Halts next target.marked (begin w)) :
    ¬alarm.eventually (checked.row w) := by
  by_cases e : supported w
  · rw [show w=input (index w) (sign w) from e] at h ⊢
    exact fun v => h ((all ..).mpr v)
  rw [Prefix.hears]
  exact offFamily w e

theorem empty : ¬alarm.eventually (checked.row []) :=
  safe _ (fun ⟨i,h⟩ => Queue.silent (p:=target) (c:=begin []) rfl i h)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Growth
