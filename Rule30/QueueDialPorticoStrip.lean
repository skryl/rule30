import Rule30.QueueDialPorticoPath

/-! A finite spatial equality guard at unit period. Its absolute launch and duration are absent from the predicate. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Portico
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
open Flare (bit)
set_option maxRecDepth 3600
set_option maxHeartbeats 230000
set_option Elab.async false
local notation "meter" => Bearing.clock
local notation "bed" => Bearing.seed


variable (p : CTS.Program) (w : Word)
def cap := (↑(TrackOrigin.tag p w).length:Int)+1

theorem blank : ∀i>cap p w,Bearing.field p w i=false := by
  have z : ∀i>cap p w,bed p w i=false := by
    intro i l
    rw [Bearing.seed,if_neg (by unfold cap at l;omega)]
    exact TrackOrigin.tail p w i l
  exact (Pulse.dark z 1).2

def unit : Clock where
  x := Bearing.field p w
  d := cap p w
  P := 1
  E := 0
  H i l := by
    by_cases e : i=cap p w
    · rw [e];exact (Pulse.dark (blank p w) 1).1
    have g : cap p w<i := by omega
    exact ((Pulse.dark (blank p w) 1).2 _ g).trans (blank p w _ g).symm
  B j := (cap p w-Flare.inspect (-31) (2^j)).toNat
  L j := by
    have g := Flare.interior (-31) (2^j)
    rw [Nat.one_mul,show cap p w-↑(cap p w-Flare.inspect (-31) (2^j)).toNat=
        Flare.inspect (-31) (2^j) by unfold cap;omega]
    exact (Bearing.west p w).changed _

variable (n : Nat)
def sizeAt := Bearing.level p w + (level p w n+3*n) + 1
def key := (unit p w).tap (sizeAt p w n)
def matchWord (x : Row) := (unit p w).matchesAt x (unit p w).x (sizeAt p w n)
def hot (x : Row) := x (key p w n) == (unit p w).x (key p w n)
def rest (t : Nat) := frame (opening p w n) t
def C := (meter p w).P*K p w n

theorem clockEq : 2^sizeAt p w n=2*C p w n := by
  rw [sizeAt,Nat.pow_succ',Nat.pow_add 2 (Bearing.level p w),←Bearing.power];rfl

theorem window (x : Row) :
    matchWord p w n x=true ↔ ∀i>key p w n,i≤cap p w → x i=Bearing.field p w i :=
  (unit p w).band ..

theorem sourceAt (t : Nat) :
    rest p w n t=(unit p w).row ((meter p w).P*start p w n+t) := by
  rw [rest,opening,Clock.row,Clock.row,show (unit p w).P=1 from rfl,Nat.one_mul,Ruler.add];rfl

theorem test (t : Nat) :
    matchWord p w n (rest p w n t)=true ↔ (2*C p w n) ∣ (meter p w).P*start p w n+t := by
  have z := (unit p w).period 0 ((meter p w).P*start p w n+t) (sizeAt p w n)
  rw [Nat.zero_add,(unit p w).zero,clockEq] at z
  rw [matchWord,sourceAt];exact z

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Portico
