import Rule30.DoubleTapePentFlow

/-!
Any finite horizon has an autonomous program with a fixed detector
and period-101 western tail. A second experiment starts with one
common program and supplies all values through the same live pin.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Flow
open Rule30.Two
open Rule30.Two.Reach.First.Flow (Stages answers)
open Circuit (request)
set_option Elab.async false

variable {α : Type} {f : Stages α} {v : α → Bool} {a : Nat → Bool}

def date (f : Stages α) (h : Nat) := tick f h+6566

def finite (f : Stages α) (v : α → Bool) (b : Bool) (h : Nat) :=
  Report.word (stream f v) (count f h) (request b)

def encoder (f : Stages α) (v : List Bool → α → Bool) (b : Bool) (h : Nat) :=
  Report.encoder (fun w => stream f (v w)) (fun _ => count f h) (fun _ => request b)

theorem physical (f : Stages α) (v : List Bool → α → Bool) (b : Bool) (h : Nat)
    (w : List Bool) : (encoder f v b h).row w=finite f (v w) b h :=
  Report.physical _ _ _ _

theorem geometry (f : Stages α) (v : List Bool → α → Bool) (b : Bool) (h : Nat)
    (w : List Bool) :
    let t := date f h+9696
    (encoder f v b h).start w=Three.Report.End.cut t ∧
    ((encoder f v b h).data w).length=Report.size t := by
  dsimp only [encoder,Report.encoder,Seal.encode,Report.erase,Report.time]
  rw [clock,List.length_ofFn]
  exact ⟨rfl,rfl⟩

theorem finite_query (f : Stages α) (v : α → Bool) (h : Nat) (j : Int) :
    finite f v false h j≠finite f v true h j ↔ j= -2 := by
  rw [finite,finite,Report.word,Report.word]
  split
  · simp;omega
  exact Pent.single _ _

theorem finite_command (f : Stages α) (v : α → Bool) (b : Bool) (h i : Nat)
    (l : i<count f h) :
    run (finite f v b h) (6201*i+533) (-249)=Barrington.read v (pin f i) := by
  obtain ⟨d,r⟩ := Report.prepared (Nat.le_of_lt l) (stream f v) (request b)
  rw [Report.lower_next l] at d
  have u := Pent.pin (b:=Barrington.read v (pin f i)) d r
  rw [Report.phase,clock,←run_add] at u
  exact u

theorem pulse (u : answers f v a) (b : Bool) (h t : Nat) :
    Report.alarm.fires (run (finite f v b h) t) ↔ t=date f h ∧ a h=b := by
  have fits : Report.fits (stream f v) (count f h) := fun _ _ => by
    rw [stream,literal_period];decide
  rw [finite,Report.exact_time fits,Report.time,clock,state u];rfl

theorem substitute (u : answers f v a) (b : Bool) (h t : Nat) (z : α → Bool) :
    Report.alarm.fires (Word.drive (bits f v h) (finite f z b h) t) ↔
      t=date f h ∧ a h=b := by
  have e := Word.driven (bits f v h) (stream f z) (fun _ => ⟨_,rfl⟩)
    (show 0+(bits f v h).length=count f h by rw [length,Nat.zero_add])
    (Report.down _ _ (request b)) (Report.here _ _ _) t
  rw [length,evaluated u] at e
  exact e

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Flow
