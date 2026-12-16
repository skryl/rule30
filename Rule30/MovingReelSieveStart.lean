import Rule30.MovingReelSieveRun

/-! One ordinary cold pulse generates the marker for the first return. -/
namespace Rule30.MovingReel.Sieve
open Quick.Seven.Library.Steer.Back (repair restore)
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race
open Rotor.Front.Pair.Compass.Queue.Flare (Base bit lit)
open Rotor.Front.Pair.Compass.Queue.Flare.Back (past)
open Cancel.Feedback (wall target)
open Gauge (wire base Shield)
open HiddenTile.Ivy.Fifo (Word)

def arrive (y : Row) : Row := fun j=>if j≤ -17 then y j else target false j
def launch (y : Row) := repair (wire true) 143 (-17) (arrive y)

variable {z y : Row} {v : Word} {n i : Nat}

theorem bare : Tip base := by
  intro j _ _
  rw [base,periodic,wall]
  exact Rotor.Front.Pair.Compass.Queue.Flare.same (by omega)

theorem start (y : Row) :
    run (launch y) 143=arrive y ∧
      ∀k : Nat,k≤143 → ∀j> (-17:Int)-↑(143:Nat)+↑k,run (launch y) k j=run (wire true) k j := by
  apply restore
  intro j h
  rw [arrive,if_neg (by omega),Gauge.pulseReturn]

theorem enter (a : Tip y) : Ready (run (launch y) 143) y ∧
    ∀k<143,¬lit (run (launch y) k) := by
  rw [(start y).1]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro j h
    rw [arrive]
    split
    · rfl
    rw [Cancel.Feedback.low _ h,a _ (by omega) h]
  · rw [Shield,Cancel.Feedback.Cascade.Stamp,Center.words_equal (y:=target false)
      (b:=6) (fun _ _=>by rw [arrive,if_neg (by omega)])]
    exact Ballot.legal
  intro k l
  have q := (start y).2 k (Nat.le_of_lt l)
  rw [lit,q _ (by omega),q _ (by omega),q _ (by omega),q _ (by omega)]
  exact Gauge.idle (Nat.le_of_lt l) _

theorem back (s : Slot) (f : Tip y) (p : Bloom.Patch y n) : Bloom.Patch (push s y) (n+1) := by
  let z := push s y
  have d : Ready (arrive z) (push s y) := by
    have t : Tip z := f.push s
    have q := (enter t).1
    rw [(start _).1] at q
    exact q
  have w : Base (run (arrive z) (ticks s)) (Bloom.west n) (246+Bloom.west n) := by
    intro j l
    rw [d.next.1 _ (by unfold Bloom.west at l;omega),p _ l]
    congr 1;omega
  intro j l
  have q := Rotor.Front.Pair.Compass.Queue.Flare.Back.past w j (by cases s <;> simp [ticks,Bloom.west] at * <;> omega)
  rw [arrive,if_pos (by unfold Bloom.west at l;omega)] at q
  change z j=_
  rw [q]
  exact Rotor.Front.Pair.Compass.Queue.Flare.same (by cases s <;> simp [ticks] <;> omega)

theorem fieldPatch (a : Tip y) (p : Bloom.Patch y n) (i : Nat) (w : Word) :
    Bloom.Patch (field y i w) (n+w.length) := by
  induction w generalizing i with
  | nil => exact p
  | cons b w ih =>
    rw [field,List.length_cons,←Nat.add_assoc]
    exact back _ (a.field _ _) (ih _)

theorem launchPatch (p : Bloom.Patch y n) : Bloom.Patch (launch y) (n+1) := by
  have w : Base (run (launch y) 143) (Bloom.west n) (246+Bloom.west n) := by
    intro j l
    rw [(start _).1,arrive,if_pos (by unfold Bloom.west at l;omega),p _ l]
    congr 1;omega
  intro j l
  rw [Rotor.Front.Pair.Compass.Queue.Flare.Back.past w j (by unfold Bloom.west at *;omega)]
  exact Rotor.Front.Pair.Compass.Queue.Flare.same (by omega)

theorem eastPatch (y : Row) (j : Int) (l : -127<j) : launch y j=bit (246+j) := by
  have g := (start y).2 0 (Nat.zero_le _) j (by omega)
  rw [run,run] at g
  rw [g,wire,if_pos rfl,Cancel.Feedback.Cascade.reference,
    Cancel.Feedback.behind 0 2 (by change (-441:Int)+314<j;omega),periodic]
  exact Rotor.Front.Pair.Compass.Queue.Flare.same (by omega)

theorem still (f : Ready z base) (k : Nat) : ¬lit (run z k) := by
  have h : z=Cancel.Feedback.Cascade.mask 314 z := by
    funext j
    rw [Cancel.Feedback.Cascade.mask]
    split
    · exact f.1 _ (by omega)
    rfl
  rw [h]
  exact (Cancel.Feedback.Cascade.Stamp.after f.2 _).1.quiet (by decide) (by unfold Cancel.color;omega)

end Rule30.MovingReel.Sieve
