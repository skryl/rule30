import Rule30.CompassBellApertureSevenSoundPowerClock

/-! The candidate starts after an actual generated stage.
One common moving ray can serve all selected empty-tape cells.
The receiver remains stationary. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Population
open Rotor.Front.Pair.Compass.Queue
open Flare.Focus.Path (elapsed)
open SparseTag (Bits)

def reserve (n : Nat) := 2*target n (maxBracket n)
def epoch (n : Nat) := period n*reserve n
def origin (n : Nat) := Later.line (epoch n)
def time (w : Bits) := period w.length*age w
def start (w : Bits) (i : Nat) := period w.length*elapsed program (raw w) i
def stages (w : Bits) := scale w.length*(reserve w.length-age w)
def offset (w : Bits) := 40*stages w
def firstLoss (w : Bits) := Shell.date (time w) (offset w)
def pin (w : Bits) := Shell.base (time w) (offset w)+33

theorem remaining (n d : Nat) : 0<delay n d := by
  have a := room n d _ (Nat.le_refl _)
  have b : 0<target n d := Nat.two_pow_pos _
  unfold delay;omega

theorem limitDate (n d k : Nat) (u : d≤maxBracket n) (l : k≤top d) :
    date n d k≤reserve n := by
  have a := room n d k l
  have b : target n d≤target n (maxBracket n) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 3 (upper u))
  unfold reserve date delay;omega

theorem budget (w : Bits) : age w≤reserve w.length := by
  have := limitDate w.length _ _ (bounded w) (brackets w).2
  have := arrival w;omega

theorem fits (w : Bits) : 533*stages w+time w=epoch w.length := by
  rw [stages,time,epoch,←Nat.mul_assoc,←pace,←Nat.mul_add,Nat.sub_add_cancel (budget w)]

theorem stageTime (w : Bits) :
    time w=start w (length w.length)+period w.length*delay w.length (bracket w) := by
  rw [time,schedule,start,Nat.mul_add]

theorem later (w : Bits) : start w (length w.length)<time w := by
  rw [stageTime]
  exact Nat.lt_add_of_pos_right (Nat.mul_pos (positive _) (remaining _ _))

theorem appointed {w : Bits} (h : Power (number w)) :
    entry w+age w=2^(3*trial w) := by
  have u := arrival w
  rw [(choose w).mp h,finalDate] at u
  exact u

theorem stopTime {w : Bits} (h : Power (number w)) :
    start w (trial w)=time w := by
  have g := (Flare.Focus.Path.reaches (liveTo w)).2
  have e : (Flare.Focus.Path.state program (raw w) (trial w)).tape=[] := (terminal h).1
  rw [e,vacant] at g
  have a := appointed h
  rw [entry] at a
  rw [start,time,Nat.add_left_cancel (g.trans a.symm)]

theorem geometry (w : Bits) : origin w.length+↑(time w)=pin w := Frame.atPort (fits w)

theorem firstIdentity (w : Bits) :
    firstLoss w+2210*stages w=Shell.date (epoch w.length) 0 := by
  have e := Frame.timing (fits w) 0
  rw [Nat.add_zero] at e
  exact e

end Rule30.Watched.Control.Seven.Edge.Sound.Population
