import Rule30.MovingReelGaugeHold

/-!
The terminal pulse has a 132-tick approach. All earlier ticks are
dark, including the seven near the four-site window. Its upper
argument may be a marker from any earlier slot.
-/
namespace Rule30.MovingReel.Gauge
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race
open Rotor.Front.Pair.Compass.Queue.Flare (bit lit first)
open Cancel.Feedback (wall)
open Cancel.Feedback.Cascade (Low Stamp)
open Quick.Seven.Library.Steer.Back (repair restore)

def base := run ether 314
def check := repair base 125 (-2) lead
def Shield (x : Row) := Stamp 314 x
def Clear (x : Row) := ∀j> (-40:Int),x j=base j

theorem phase (k : Nat) (j : Int) : run base k j=bit (246+j+39*↑k) := by
  rw [base,←run_add,periodic]
  exact Rotor.Front.Pair.Compass.Queue.Flare.same (by omega)

theorem safe (k : Nat) : ¬lit (run base k) := by
  rw [base,←run_add]
  exact (Cancel.Feedback.Cascade.background _).quiet (by decide) (by unfold Cancel.color;omega)

theorem fitting :
    run check 125=lead ∧ ∀k : Nat,k≤125 → ∀j> (-2:Int)-↑(125:Nat)+↑k,run check k j=run base k j := by
  apply restore
  intro j h
  rw [lead,if_neg (by omega),phase]
  exact Rotor.Front.Pair.Compass.Queue.Flare.same (by omega)

theorem openField {j : Int} (w : -127<j) : check j=base j := by
  have q := fitting.2 0 (by decide) j (by omega)
  rw [run,run] at q
  exact q

theorem approach (k : Nat) (j : Int) (w : -127+↑k<j) :
    run check k j=run base k j := by
  apply light_cone
  exact fun _ l _=>openField (by omega)

theorem early (k : Nat) (l : k<132) : ¬lit (run check k) := by
  by_cases h : k<125
  · rw [lit,approach _ _ (by omega),approach _ _ (by omega),approach _ _ (by omega),
      approach _ _ (by omega)]
    exact safe k
  rw [show k=125+(k-125) by omega,run_add,fitting.1]
  exact dark (by omega)

theorem deliver : run check 132=pulse := by
  rw [show 132=125+7 by decide,run_add,fitting.1,arrived]

theorem firstCheck : first check 163 := by
  rw [show 163=132+31 by decide]
  apply first.shift _ early
  rw [deliver];exact hot

variable {z : Row} {k : Nat} {j : Int}

theorem shielded (h : Low z check) (w : -127+↑k<j) :
    run z k j=run (Cancel.Feedback.Cascade.mask 314 z) k j := by
  apply light_cone
  intro i l _
  rw [Cancel.Feedback.Cascade.mask]
  split
  · rw [h _ (by omega),openField (by omega)];rfl
  rfl

theorem below (h : Low z check) (a : Shield z) (m : k≤132) :
    Low (run z k) (run check k) := by
  intro j l
  induction k generalizing j with
  | zero => exact h _ l
  | succ k ih =>
    by_cases w : -127+↑(k+1:Nat)<j
    · rw [shielded h w,approach _ _ w,phase,(Stamp.after a _).1 _ l]
      apply Rotor.Front.Pair.Compass.Queue.Flare.same
      unfold Cancel.color
      omega
    rw [run,run,step,step,ih (by omega) _ (by omega),ih (by omega) _ l]
    by_cases s : j+1<6
    · rw [ih (by omega) _ s]
    have g : run check k j=true := by
      rw [show k=131 by omega,show j=5 by omega,approach _ _ (by decide),phase]
      decide +kernel
    rw [localRule,localRule,g,Bool.true_or,Bool.true_or]

theorem quiet (h : Low z check) (a : Shield z) (k : Nat) : ¬lit (run z k) := by
  by_cases w : k<132
  · have p := below h a (Nat.le_of_lt w)
    rw [lit,p _ (by decide),p _ (by decide),p _ (by decide),p _ (by decide)]
    exact early _ w
  have p := below h a (Nat.le_refl 132)
  rw [deliver] at p
  rw [show k=132+(k-132) by omega,run_add]
  apply silent p
  rw [allowed,Center.words_equal (y:=run (Cancel.Feedback.Cascade.mask 314 z) 132) (b:=6)
    (fun i _=>shielded h (by omega))]
  exact Cancel.Feedback.andRight (s:=Cancel.limit 6) (by decide +kernel) (Stamp.after a 132).2

end Rule30.MovingReel.Gauge
