import Rule30.QueueDialGlideResult

/-! A fixed period-six west has complementary phases three cells apart. After seven ticks it vanishes away from the seam. -/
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

def phase (i : Int) : Fin 6 := ⟨(i%6).toNat,by omega⟩
def wheel : Nat → Fin 6 → Bool
  | 0,i => decide (3≤(4+i.val)%6)
  | n+1,i => localRule (wheel n i) (wheel n (i+1)) (wheel n (i+2))
def sky (i : Int) := wheel 0 (phase i)

theorem flipped (i : Int) : sky (i+9)= !sky i := by
  have h : phase (i+9)=phase i+3 := by
    apply Fin.ext;simp only [phase,Fin.add_def];omega
  rw [sky,h,sky]
  exact (by decide : ∀a:Fin 6,wheel 0 (a+3)= !wheel 0 a) _

theorem cycles (t : Nat) (i : Int) : frame sky t i=wheel t (phase i) := by
  induction t generalizing i with
  | zero => rw [Ruler.origin];rfl
  | succ t ih =>
    have a : phase (i+1)=phase i+1 := by
      apply Fin.ext;simp only [phase,Fin.add_def];omega
    have b : phase (i+2)=phase i+2 := by
      apply Fin.ext;simp only [phase,Fin.add_def];omega
    rw [Ruler.add,frame,run,run,Rule30.step,Int.natCast_one,show i+1-1=i by omega,
      show i+1+1=i+2 by omega,ih,ih,ih,a,b,wheel]

theorem dark (t : Nat) (l : 7≤t) (i : Fin 6) : wheel t i=false := by
  induction t generalizing i with
  | zero => omega
  | succ n ih =>
    by_cases e : n=6
    · rw [e];exact (by decide +kernel : ∀a:Fin 6,wheel 7 a=false) _
    rw [wheel,ih (by omega),ih (by omega),ih (by omega)];rfl

def anchor (j : Nat) : Int := (if j=0 then 0 else 1)-6*(↑(2^j:Nat)+1)

theorem far (j : Nat) : anchor j+2*↑(2^j:Nat)<0 := by
  have : 0<(↑(2^j:Nat):Int) := by exact_mod_cast Nat.two_pow_pos j
  unfold anchor;split <;> omega

theorem transient (j : Nat) : frame sky (2^j) (anchor j)≠sky (anchor j) := by
  rw [cycles,sky]
  by_cases g : j=0
  · rw [g];decide
  have e : phase (anchor j)=1 := by
    apply Fin.ext;rw [phase,anchor,if_neg g];change ((1-6*(↑(2^j:Nat)+1):Int)%6).toNat=1;omega
  rw [e]
  by_cases f : j=1
  · rw [f];decide
  by_cases m : j=2
  · rw [m];decide
  have a : 7≤2^j := Nat.le_trans (by decide : 7≤(2:Nat)^3) (Nat.pow_le_pow_right (by decide) (by omega))
  rw [dark _ a];decide

theorem boundary (x : Row) (c : Int) (west : ∀i<c,x i=sky (i-c))
    (t : Nat) (i : Int) (h : i+2*↑t<c) : frame x t i=frame sky t (i-c) := by
  induction t generalizing i with
  | zero => rw [Ruler.origin,Ruler.origin,west i (by omega)]
  | succ n ih =>
    rw [Ruler.add,Ruler.add sky]
    conv => lhs; rw [frame,run,run,Rule30.step]
    conv => rhs; rw [frame,run,run,Rule30.step]
    rw [
      Int.natCast_one,ih _ (by omega),ih _ (by omega),ih _ (by omega)]
    congr 2 <;> omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Mirror
