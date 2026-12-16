import Rule30.QueueDialCoastMotion

/-! An explicit trajectory witness on all ordinary ticks. Its sector index only identifies the piece of the proved path in the global spacetime diagram. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Coast
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
open Flare (bit)
set_option maxRecDepth 3600
set_option maxHeartbeats 230000
set_option Elab.async false
open Gong (release)
open Gauge (rail root)
local notation "H" => Gauge.front
local notation "W" => Gauge.rear
local notation "meter" => Bearing.clock
local notation "unitClock" => Portico.unit
variable (p : CTS.Program) (w : Word)

theorem apart (n : Nat) : stamp p w n+extra (H p w n)<stamp p w (n+1) := by
  have a : Gauge.age p w n<Gauge.age p w (n+1) := by
    by_cases g : flow p w n=[]
    · have y : flow p w (n+1)=[] := by rw [HiddenTile.Ivy.Fifo.tick,g];rfl
      have f : Gauge.age p w n=H p w n*2 := by rw [Gauge.age,release,g,body];rfl
      have r : Gauge.age p w (n+1)=H p w (n+1)*2 := by rw [Gauge.age,release,y,body];rfl
      rw [f,r,eight];have := width p w n;omega
    exact Gong.rises p (Bearing.level p w) w n g
  have := add p w n
  unfold stamp age;omega

theorem ascending (m n : Nat) (l : m≤n) : stamp p w m≤stamp p w n := by
  induction n with
  | zero => rw [show m=0 by omega];omega
  | succ n ih =>
    by_cases e : m=n+1
    · rw [e];omega
    have f := ih (by omega);have := apart p w n;omega

def sector (p : CTS.Program) (w : Word) : Nat → Nat
  | 0 => 0
  | t+1 =>
    let n := sector p w t
    if stamp p w (n+1)≤t+1 then n+1 else n

theorem bounded (t : Nat) :
    (sector p w t=0 ∨ stamp p w (sector p w t)≤t) ∧ t<stamp p w (sector p w t+1) := by
  induction t with
  | zero => rw [sector];unfold stamp;omega
  | succ t ih =>
    rw [sector]
    split
    · have := apart p w (sector p w t+1);omega
    omega

theorem active (t n : Nat) (l : stamp p w n≤t) (r : t<stamp p w (n+1)) :
    sector p w t=n := by
  have g := bounded p w t
  rcases Nat.lt_trichotomy (sector p w t) n with e|e|e
  · have := ascending p w (sector p w t+1) n (by omega);omega
  · exact e
  have := ascending p w (n+1) (sector p w t) (by omega);omega

def position (t : Nat) := (t:Int)+segment p w (sector p w t) t

theorem origin : position p w 0= -1 := by
  rw [position,sector,opened p w 0 0 (Nat.zero_le _),entry];rfl

theorem continuous (g : w≠[]) (t : Nat) :
    position p w (t+1)=position p w t ∨ position p w (t+1)=position p w t+1 := by
  have m := unitStep p w (sector p w t) t
  rw [position,position,sector]
  split
  · rename_i l
    have f := (bounded p w t).2
    have a := apart p w (sector p w t)
    have b : segment p w (sector p w t) t=key p w (sector p w t) := by
      rw [segment,parked _ _ _ (fits p w _ g) (by omega),stop]
    rw [opened p w (sector p w t+1) (t+1) (by omega),entry,b]
    omega
  omega

theorem interval (n s : Nat) (l : s≤extra (H p w n)) :
    position p w (stamp p w n+s)=↑(stamp p w n+s:Nat)+entry p w n-
      ↑(drift (H p w n) (stops p w n) s) := by
  have e := apart p w n
  rw [position,active p w _ n (by omega) (by omega),segment,Nat.add_sub_cancel_left]
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Coast
