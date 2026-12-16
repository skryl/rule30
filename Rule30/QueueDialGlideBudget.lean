import Rule30.QueueDialGlideLayout

/-! Every test fits in its public block. The initial displacement depends only on the static lengths, never the evolution. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Glide
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
open Flare (bit)
set_option maxRecDepth 3600
set_option maxHeartbeats 230000
set_option Elab.async false
open Gong (release)
open DoubleRelay.Bobbin.Track hiding frame
local notation "B" => Penta.Path.begin
local notation "T" => Penta.Path.trace
open Gauge (rail root)
local notation "H" => Gauge.front
local notation "W" => Gauge.rear
local notation "meter" => Bearing.clock
local notation "unitClock" => Portico.unit

variable (p : CTS.Program) (w : Word) (n d : Nat)
def mark := block (pad p w) d+1+Gauge.age p w n

theorem budget (l : n<d) :
    Gauge.rank p w n+(3*(flow p w n).length+4)≤(pad p w+d)*(pad p w+d) := by
  have h : (flow p w n).length≤w.length+n*Retry.Sparse.largest p := Retry.Sparse.growth p w n
  let z := pad p w+d
  have nn : n≤z := by unfold z;omega
  have pos : 1≤z := by omega
  have e : needed p w≤z := Nat.le_trans (ample p w) (Nat.le_add_right ..)
  unfold needed at e
  have f := Nat.mul_le_mul_left z e
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_add,Nat.mul_left_comm z 3 (Retry.Sparse.largest p)] at f
  have g := Nat.le_mul_of_pos_left (Bearing.level p w+3*w.length) pos
  rw [Nat.mul_add] at g
  have m := Nat.mul_le_mul_right (Retry.Sparse.largest p) nn
  change Gauge.rank p w n+(3*(flow p w n).length+4)≤z*z
  unfold Gauge.rank
  omega

theorem inside (l : n<d) :
    mark p w n d+H p w n*6 < block (pad p w) (d+1) := by
  let a := 3*(flow p w n).length
  have m : body (flow p w n)+2+6+1<2^(a+4) := by
    have h : body (flow p w n)<2^a := bounded _
    have g := Nat.two_pow_pos a
    rw [Nat.pow_add];omega
  have e := Nat.pow_le_pow_right (by decide : 0<2) (budget p w n d l)
  rw [Nat.pow_add] at e
  have f := Nat.mul_lt_mul_of_pos_left m (Nat.two_pow_pos (Gauge.rank p w n))
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_one] at f
  unfold a at f
  have g := Nat.two_pow_pos (Gauge.rank p w n)
  have b := doubled (pad p w) d
  unfold mark Gauge.age release Gauge.front block Penta.Path.begin at *
  omega

theorem exposed : mark p w n d - block (pad p w) d - 1 = Gauge.age p w n := by
  unfold mark;omega

theorem west : (unitClock p w).tap (Bearing.level p w+d)< -↑d := by
  induction d with
  | zero =>
    simpa using Gauge.negative p w (Bearing.level p w) (Nat.le_refl _)
  | succ j ih =>
    have := (unitClock p w).decrease (Bearing.level p w+j)
    rw [←Nat.add_assoc];omega

theorem replay (u : Nat) (l : block (pad p w) d+1+u<block (pad p w) (d+1)) :
    stream p w (block (pad p w) d+1+u)=(unitClock p w).row u (-↑d) := by
  have ge : Bearing.level p w+d≤(pad p w+d)*(pad p w+d) := by
    have m : 1≤pad p w+d := by unfold pad;omega
    have f := Nat.le_mul_of_pos_left (pad p w+d) m
    have g := ample p w
    unfold needed at g;omega
  obtain ⟨k,e⟩ : 2^(Bearing.level p w+d)∣block (pad p w) d := Nat.pow_dvd_pow 2 ge
  rw [focus p w d _ (by omega) l,show block (pad p w) d+1+u=1+(u+block (pad p w) d) by omega,
    ←Gong.visit,e]
  exact (unitClock p w).periodic u _ k _ (west p w d)

theorem sample (l : n<d) (u : Nat) (m : u≤H p w n*6) :
    stream p w (mark p w n d+u)=(unitClock p w).row (Gauge.age p w n+u) (-↑d) := by
  have f := inside p w n d l
  rw [mark,Nat.add_assoc]
  exact replay p w d _ (by unfold mark at f;omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Glide
