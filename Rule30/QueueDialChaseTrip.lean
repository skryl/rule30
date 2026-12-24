import Rule30.QueueDialChasePath

/-! An explicit continuous trajectory on ordinary ticks. The sector
number is a witness for the proof. The observer uses the width laps
and the first physical mismatch to make its moves. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Chase
open Pulse (Word)
open Ruler (frame)
open Gauge (age)
open Gong (release)
local notation "flow" => HiddenTile.Ivy.Fifo.line
set_option Elab.async false
set_option maxRecDepth 3600
set_option maxHeartbeats 500000

variable (p : CTS.Program) (w : Word)

def scan (n : Nat) := 1+age p w n+Gauge.front p w n*4

theorem positive (n : Nat) : 0<Gauge.front p w n := Nat.two_pow_pos _

theorem gap (n : Nat) : age p w n + Gauge.front p w n*8 ≤ age p w (n+1) := by
  have f : Gauge.rank p w (n+1)=Gauge.rank p w n+3 := by unfold Gauge.rank;omega
  rw [age,age,Gauge.front,f]
  cases y : flow p w n with
  | nil =>
    have a : flow p w (n+1)=[] := by rw [HiddenTile.Ivy.Fifo.tick,y];rfl
    rw [a,release,release,body,Nat.pow_add _ _ 3]
    omega
  | cons b v =>
    rw [ForwardLoom.Spur.Walker.symbols p w n b v y]
    apply Nat.le_trans _ (show release (Gauge.rank p w n+3) v ≤
        release (Gauge.rank p w n+3) (v++production p (3*n) b) from
      Nat.mul_le_mul_left _ (by rw [Queue.append];omega))
    rw [←Gauge.gap]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by cases b <;> decide)) _

theorem later (n : Nat) : scan p w n + Gauge.front p w n*4 < scan p w (n+1) := by
  have := positive p w (n+1)
  have := gap p w n
  unfold scan;omega

theorem walking (g : w≠[]) (n : Nat) :
    base p w n≤base p w (n+1) ∧ base p w (n+1)<Gauge.front p w n*4 := by
  let b := (flow p w n).headD false
  have a := safe p w n b
  let j := Cursor.initial p w+3*n
  have u := Cursor.starts p w
  have r : Gauge.rank p w n=j+1 := by unfold j Gauge.rank;omega
  have h := inside p w j (by unfold j;omega) g b
  rw [←r] at h
  change base p w n≤depth p w (rank (Gauge.rank p w n) b)/2 ∧
    depth p w (rank (Gauge.rank p w n) b)/2<2^Gauge.rank p w n*4
  omega

def segment (n t : Nat) :=
  min (base p w (n+1)) (base p w n + (t-scan p w n))

theorem ordered (m n : Nat) (l : m≤n) : scan p w m≤scan p w n := by
  induction n with
  | zero => rw [show m=0 by omega];exact Nat.le_refl _
  | succ n ih =>
    by_cases e : m=n+1
    · rw [e];exact Nat.le_refl _
    have := ih (by omega);have := later p w n;omega

def sector (p : CTS.Program) (w : Word) : Nat → Nat
  | 0 => 0
  | t+1 =>
    let n := sector p w t
    if scan p w (n+1)≤t+1 then n+1 else n

theorem bounded (t : Nat) :
    (sector p w t=0 ∨ scan p w (sector p w t)≤t) ∧ t<scan p w (sector p w t+1) := by
  induction t with
  | zero => rw [sector];unfold scan;omega
  | succ t ih =>
    rw [sector]
    split
    · have := later p w (sector p w t+1);omega
    omega

theorem active (t n : Nat) (l : scan p w n≤t) (r : t<scan p w (n+1)) :
    sector p w t=n := by
  have g := bounded p w t
  rcases Nat.lt_trichotomy (sector p w t) n with e|e|e
  · have := ordered p w (sector p w t+1) n (by omega);omega
  · exact e
  have := ordered p w (n+1) (sector p w t) (by omega);omega

/-- Physical coordinate of the right-hand cell of the probe. -/
def position (t : Nat) := (t:Int)-1-2*↑(segment p w (sector p w t) t)

theorem origin : position p w 0= -1 := by
  simp [position,sector,segment,base]

theorem speed (g : w≠[]) (t : Nat) :
    position p w (t+1)=position p w t+1 ∨ position p w (t+1)=position p w t-1 := by
  rw [position,position,sector]
  split
  · have := bounded p w t
    have := later p w (sector p w t)
    have := walking p w g (sector p w t)
    have := walking p w g (sector p w t+1)
    unfold segment;omega
  unfold segment;omega

theorem interval (n s : Nat) (l : s≤Gauge.front p w n*4) :
    position p w (scan p w n+s)=↑(scan p w n+s:Nat)-1-
      2*↑(min (base p w (n+1)) (base p w n+s)) := by
  have e := later p w n
  rw [position,active p w _ n (by omega) (by omega),segment,Nat.add_sub_cancel_left]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Chase
