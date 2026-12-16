import Rule30.QueueDialMirrorLayout

/-! Every test fits the public trajectory. Reducing a sample by the public block origin preserves the observed bit. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Mirror
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
set_option maxRecDepth 5200
set_option maxHeartbeats 240000
set_option Elab.async false
open Gong (release)
open DoubleRelay.Bobbin.Track hiding frame
local notation "B" => Penta.Path.begin
local notation "T" => Penta.Path.trace
open Glide (block delay doubled grows early late same next hop)
open Gauge (laps measured push grow)
variable (p : CTS.Program) (w : Word) (n d : Nat)
def mark := block (pad p w) d+age p w n

theorem budget (l : n<d) :
    rank w n+(3*(flow p w n).length+4)≤(pad p w+d)*(pad p w+d) := by
  have h : (flow p w n).length≤w.length+n*Retry.Sparse.largest p := Retry.Sparse.growth p w n
  let z := pad p w+d
  have nn : n≤z := by unfold z;omega
  have pos : 1≤z := by omega
  have e : needed p w≤z := Nat.le_trans (ample p w) (Nat.le_add_right ..)
  unfold needed at e
  have f := Nat.mul_le_mul_left z e
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_add,Nat.mul_left_comm z 3 (Retry.Sparse.largest p)] at f
  have g := Nat.le_mul_of_pos_left (base w+3*w.length) pos
  rw [Nat.mul_add] at g
  have m := Nat.mul_le_mul_right (Retry.Sparse.largest p) nn
  change rank w n+(3*(flow p w n).length+4)≤z*z
  unfold rank
  omega

theorem inside (l : n<d) :
    mark p w n d+front w n*6 < block (pad p w) (d+1) := by
  let a := 3*(flow p w n).length
  have m : body (hide (mask w) (flow p w n))+2+6+1<2^(a+4) := by
    have h : body (hide (mask w) (flow p w n))<2^a := by
      have z := bounded (hide (mask w) (flow p w n));rw [extent] at z;exact z
    have g := Nat.two_pow_pos a
    rw [Nat.pow_add];omega
  have e := Nat.pow_le_pow_right (by decide : 0<2) (budget p w n d l)
  rw [Nat.pow_add] at e
  have f := Nat.mul_lt_mul_of_pos_left m (Nat.two_pow_pos (rank w n))
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_one] at f
  unfold a at f
  have g := Nat.two_pow_pos (rank w n)
  have b := doubled (pad p w) d
  unfold mark age release front block Penta.Path.begin at *
  omega

theorem exposed : mark p w n d - block (pad p w) d = age p w n := by
  unfold mark;omega


theorem west : (clock w).tap (base w+d)< -↑d := by
  have f := descent w (base w+d)
  unfold base
  unfold base cap seam at f
  split at f <;> omega

theorem replay (u : Nat) (l : block (pad p w) d+u<block (pad p w) (d+1)) :
    stream p w (block (pad p w) d+u)=(clock w).row u (-↑d) := by
  have ge : base w+d≤(pad p w+d)*(pad p w+d) := by
    have m : 1≤pad p w+d := by unfold pad;omega
    have f := Nat.le_mul_of_pos_left (pad p w+d) m
    have g := ample p w
    unfold needed at g;omega
  obtain ⟨k,e⟩ : 2^(base w+d)∣block (pad p w) d := Nat.pow_dvd_pow 2 ge
  rw [focus p w d _ (by omega) l,Nat.add_comm (block _ _) u,e]
  have g : (clock w).row (u+2^(base w+d)*k)=frame (origin w) (u+2^(base w+d)*k) := by
    rw [Clock.row,show (clock w).P=1 from rfl,Nat.one_mul];rfl
  rw [←g]
  exact (clock w).periodic u _ k _ (west w d)

theorem sample (l : n<d) (u : Nat) (m : u≤front w n*6) :
    stream p w (mark p w n d+u)=(clock w).row (age p w n+u) (-↑d) := by
  have f := inside p w n d l
  rw [mark,Nat.add_assoc]
  exact replay p w d _ (by unfold mark at f;omega)


end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Mirror
