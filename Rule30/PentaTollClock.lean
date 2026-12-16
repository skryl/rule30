import Rule30.PentaTollRun

/-! The detector is a translation of the Holly receiver.
Each observed launch announces the newly generated state. -/
namespace Rule30.Penta.Toll
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly.Home hiding anchor mark
open Rule30.Two.Feedback.Five (State)
set_option Elab.async false
variable {x y : Row} {p : Program} {a : State} {s : Nat → State} {n t k : Nat}

theorem Boarding.shows (g : Boarding x y 2) : detector.fires (run x 965) := by
  have q : Launched (start x) 5752 0 (endTape y) := g.takeoff
  rw [fires]
  intro j l u
  change start x j=Holly.Home.signal j
  rw [Holly.Home.signal]
  split
  · rename_i b
    rw [q.2.1 _ b,arm,if_neg (by unfold rail;omega)]
  have e := q.2.2 j.toNat (by omega)
  rwa [show (0:Int)+↑j.toNat=j by omega] at e

def fixed (x : Row) := Fir.view x (-4740)
def heard (x : Row) (t : Nat) := ∀u,u<18080 → run x (t+u) (-5590)=beat 0 u

theorem fixedWord (x : Row) (t : Nat) : heard x t ↔ found (fixed x) t := by
  simp only [found,heard,fixed,Fir.view_run]
  rfl

def plate : Detector where
  start := -4740+detector.start
  pattern := detector.pattern
  nonempty := detector.nonempty

theorem shifted (x : Row) (t : Nat) :
    plate.fires (run x t) ↔ detector.fires (run (fixed x) t) := by
  rw [fixed,Fir.view_run]
  simp only [plate,Detector.fires,Fir.view,Int.add_assoc]

end Rule30.Penta.Toll
