import Rule30.QueueDialSkateResult

/-! A single observer tests consecutive rays. Stay on the first ray whose observed bit changes, then resume from that ray at the following command. -/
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
def early (h k : Nat) := 8*h*k+4*h
def late (h k : Nat) := early h k+2*h
def extra (h : Nat) := 63*(h*h)
def before (x : Row) (i : Int) (h k : Nat) := frame x (early h k) (i-↑k)
def after (x : Row) (i : Int) (h k : Nat) := frame x (late h k) (i-↑k)

def test (x : Row) (i : Int) (h k : Nat) (b : Bool) :=
  k<4*h ∧ (∀d<k,before x i h d=after x i h d) ∧
    before x i h k≠after x i h k ∧ b=(before x i h k==rail (i-↑k))

variable (p : CTS.Program) (w : Word) (n : Nat)

def age := Gauge.age p w n+H p w n*H p w n
def stamp := 1+age p w n
def key := (unitClock p w).tap (Gauge.rank p w n+1)
def entry (p : CTS.Program) (w : Word) : Nat → Int
  | 0 => -1
  | n+1 => key p w n
def stops := (entry p w n-key p w n).toNat
def current := frame (root p w) (age p w n)

theorem width : 0<H p w n := Nat.two_pow_pos _

theorem doubles : 2^(Gauge.rank p w n+1)=2*H p w n := by
  rw [Nat.pow_succ'];rfl

theorem eight : H p w (n+1)=H p w n*8 := by
  have e : Gauge.rank p w (n+1)=Gauge.rank p w n+3 := by unfold Gauge.rank;omega
  rw [Gauge.front,Gauge.front,e,Nat.pow_add _ (Gauge.rank p w n) 3]

theorem add : H p w n*H p w n+extra (H p w n)=H p w (n+1)*H p w (n+1) := by
  rw [eight,extra,Nat.mul_mul_mul_comm]
  omega

theorem negative : key p w n<0 := Gauge.negative p w _ (by unfold Gauge.rank;omega)

theorem advance : key p w n<entry p w n := by
  cases n with
  | zero =>
    have f := Gauge.negative p w (Gauge.rank p w 0) (Nat.le_add_right ..)
    have l := (unitClock p w).decrease (Gauge.rank p w 0)
    rw [key,entry];omega
  | succ n =>
    rw [key,entry,key]
    apply Clock.decreasing
    unfold Gauge.rank;omega

theorem start : entry p w n<0 := by
  cases n with
  | zero => rw [entry];decide
  | succ n => rw [entry];exact negative ..

theorem stop : entry p w n-↑(stops p w n)=key p w n := by
  have := advance p w n
  unfold stops;omega

theorem fits (g : w≠[]) : stops p w n<4*H p w n := by
  have e := Skate.ready p w g
  have z : 12≤2^(Gauge.rank p w n+1) :=
    Nat.le_trans (by decide : 12≤(2:Nat)^4) (Nat.pow_le_pow_right (by decide)
      (by unfold Gauge.rank;omega))
  have a := Skate.closer p w _ z
  rw [doubles,←key] at a
  have := start p w n
  have := width p w n
  unfold stops;omega

theorem changes (k : Nat) :
    Rightmost (frame (current p w n) (late (H p w n) k))
      (frame (current p w n) (early (H p w n) k)) (key p w n) := by
  rw [current,←Ruler.add,←Ruler.add,Gauge.member,Gauge.member,late,←Nat.add_assoc,←doubles]
  exact (unitClock p w).front ..

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Coast
