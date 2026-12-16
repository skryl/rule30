import Rule30.MovingReelBloomGuard

/-! A common exterior for every block, independent of the data. -/
namespace Rule30.MovingReel.Bloom
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race
open Rotor.Front.Pair.Compass.Queue.Flare (bit Base)
open Rotor.Front.Pair.Compass.Queue.Flare.Back (past)
open Cancel.Feedback.Cascade (Low load pull splice)
open Gauge (base)
open Ballot (probe)
open HiddenTile.Ivy.Fifo (Word)

def west (n : Nat) : Int := -40-4576*↑n
def Patch (z : Row) (n : Nat) := ∀j<west n,z j=bit (246+j)

variable {x y z : Row} {d n m : Nat}

theorem basis : Patch base 0 := by
  intro j _
  rw [base,periodic]
  exact Rotor.Front.Pair.Compass.Queue.Flare.same (by omega)

theorem Patch.expand (a : Patch y n) (l : n≤m) : Patch y m :=
  fun _ h=>a _ (by unfold west at *;omega)

theorem Patch.one (a : Patch y n) (f : Low z (load x d y)) (t : d=11 ∨ d=143) :
    Patch z (n+1) := by
  have g : Base (run (load x d y) d) (west n) (246+west n) := by
    intro j l
    rw [(pull _ _ _).1,splice,if_pos (by unfold west at l;omega),a _ l]
    congr 1;omega
  intro j w
  rw [f _ (by unfold west at w;omega),past g _ (by unfold west at *;omega)]
  exact Rotor.Front.Pair.Compass.Queue.Flare.same (by omega)

theorem Patch.push (a : Patch y n) (b : Bool) : Patch (Bloom.push b y) (n+1) :=
  a.one (x:=Gauge.wire b) (d:=duration b) (fun _ _=>rfl) (by cases b <;> decide)

theorem Patch.check (a : Patch y n) : Patch (probe y) (n+1) :=
  a.one (x:=Ballot.locked) (d:=143) (fun _ h=>by rw [probe,if_pos h]) (.inr rfl)

theorem Patch.field (a : Patch y n) (w : Word) : Patch (Bloom.field w y) (n+w.length) := by
  induction w with
  | nil => exact a
  | cons b w ih => rw [Bloom.field,List.length_cons,←Nat.add_assoc];exact ih.push b

theorem exterior (a : Safe y) (p : Patch y n) {j : Int} (l : j<west n ∨ -40<j) :
    y j=bit (246+j) := by
  rcases l with l|l
  · exact p _ l
  rw [a.clear.weak _ l,base,periodic]
  exact Rotor.Front.Pair.Compass.Queue.Flare.same (by omega)

end Rule30.MovingReel.Bloom
