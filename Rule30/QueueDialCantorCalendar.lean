import Rule30.QueueDialCantorScaled

/-! A separate timed copy of the literal header and tape for every candidate rank and launch phase. The calendar depends only on width, program and quota. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Cantor
open Pulse (Word)
open Fast (Clock raw shape)
open Ruler (frame)
open Flare (Base)
open Flare.Focus.Path (live)
open Flare.Mill (trace double splice)
open Flare.Mill.Socket (Hit Quiet)
open Binary (age parse Move elapsed)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track.Timing (ten warning)
local notation "program" => TrackSignal.table
local notation "tapeAt" => HiddenTile.Ivy.Fifo.line
set_option maxRecDepth 1800
set_option maxHeartbeats 80000


def count (h : Nat) := 143*(h+1)
def slot (j t : Nat) := 143*j+t
def epoch (j : Nat) := 2053*2^j
def height (h : Nat) := 5*2^(h+30)
def waitAt (h j : Nat) := height h-epoch j

variable (P w : Word) (h : Nat)

def bundle := Choir.pack (raw (program P)++w) (count h)
def basePeriod := Seal.period (program P) (bundle P w h)
def duration := Quota.durationAt P w h
def boost := 40*duration P w h+1000*(h+1)
def pace := 143*basePeriod P w h*2^boost P w h
def cycles := basePeriod P w h*2^boost P w h*height h
def delay := 143*cycles P w h
def station := Quota.station (Quota.code P w h) (cycles P w h)
def place := Lead.pin (station P w h)
def anchor := place P w h-19
def opening := delay P w h+duration P w h
def launch := opening P w h+28
def due := opening P w h+Lead.due (station P w h)
def layout := Quota.sensor P w (bundle P w h) h (cycles P w h)
def encode (P : Word) (h : Nat) := Seal.encode (fun w => layout P w h)
def row := (encode P h).row w
def instant (j t k : Nat) := slot j t+pace P w h*(waitAt h j+age k (tapeAt (program P) w k))
def runner (j t : Nat) := reader (boost P w h) (layout P w h) w (slot j t) (waitAt h j)
def address (j : Nat) := (layout P w h).runner.tap (boost P w h+(j+1))
def stride (j : Nat) := pace P w h*2^j

theorem installed : row P w h=(layout P w h).board := Seal.encoded _ _

theorem inverse : row P w h=(layout P w h).rewind := by
  rw [installed];symm
  apply Seal.Layout.inverse
  change basePeriod P w h ∣ 143*cycles P w h
  rw [cycles,Nat.mul_left_comm,Nat.mul_assoc]
  exact Nat.dvd_mul_right _ _

theorem dimensions (v : Word) (e : w.length=v.length) :
    pace P w h=pace P v h ∧ delay P w h=delay P v h ∧ due P w h=due P v h := by
  have m : (bundle P w h).length=(bundle P v h).length :=
    Choir.widths (raw (program P)++w) (v:=raw (program P)++v)
      (by rw [List.length_append,List.length_append,e]) (count h)
  have p : basePeriod P w h=basePeriod P v h := by
    unfold basePeriod Seal.period Seal.order Seal.radius Seal.width;rw [m]
  have z : duration P w h=duration P v h := Quota.sameTime _ _ _ _ e
  have b : boost P w h=boost P v h := by unfold boost;rw [z]
  have d : cycles P w h=cycles P v h := by unfold cycles;rw [b,p]
  have a : delay P w h=delay P v h := by unfold delay;rw [d]
  have y : station P w h=station P v h := by
    change duration P w h+1+delay P w h=duration P v h+1+delay P v h
    rw [a,z]
  exact ⟨by unfold pace;rw [b,p],a,by unfold due opening;rw [a,y,z]⟩

theorem factor : delay P w h=pace P w h*height h := by
  rw [delay,cycles,pace,←Nat.mul_assoc,←Nat.mul_assoc]

theorem offset (j : Nat) (l : j≤h) : waitAt h j+epoch j=height h := by
  have a := Nat.pow_le_pow_right (by decide : 0<2) l
  unfold waitAt epoch height
  rw [Nat.pow_add,show 2^30=1073741824 by decide];omega

theorem large (j : Nat) (l : j≤h) :
    0<pace P w h ∧ boost P w h<stride P w h j ∧ 2053*stride P w h j≤delay P w h := by
  have a : 0<basePeriod P w h := Nat.two_pow_pos _
  have b : 0<143*basePeriod P w h := by omega
  have g : 2^boost P w h≤pace P w h := Nat.le_mul_of_pos_left _ b
  have v : boost P w h<2^boost P w h := Nat.lt_two_pow_self
  have x : pace P w h≤stride P w h j := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  refine ⟨by omega,by omega,?_⟩
  rw [factor,stride,Nat.mul_left_comm 2053]
  exact Nat.mul_le_mul_left _ (by have := offset h j l;unfold epoch at *;omega)

theorem window {j t : Nat} (l : j≤h) (u : t<143) : slot j t<count h := by unfold slot count;omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Cantor
