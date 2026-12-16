import Rule30.QueueDialDuskResult

/-! Every compiled input starts with two zeroes, so its label is literal and its moving field starts at phase zero. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dusk.Dawn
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

theorem zeroLabel (i : Nat) (w : Word) : hide false i w=w := by
  induction w generalizing i with
  | nil => rfl
  | cons b v ih => rw [hide,ih];cases b <;> rfl

theorem zeroVeil (i : Nat) (w : Word) : veil false i w=w := by
  induction w generalizing i with
  | nil => rfl
  | cons b v ih => rw [veil,ih,part];split <;> cases b <;> rfl

theorem lowDelay (w : Word) (k : Nat) (l : 2≤k) : mask (Penta.Twin.delay k w)=false := by
  rw [Penta.Twin.delay,show k=k-2+1+1 by omega,List.replicate_succ,List.replicate_succ]
  rfl

theorem warm {Q : Type} [DecidableEq Q] {p : Penta.Counter.Program Q}
    (d : Penta.Twin.Timing p) (wide : 20*d.F≤d.A) (s : Two.Config Q) :
    mask (Penta.Twin.install d s)=false := by
  rw [Penta.Twin.install,Penta.Twin.scheduled]
  apply lowDelay
  have h := d.positive
  have l : 16≤Penta.Twin.capacity (s.x+s.y+1) :=
    Nat.pow_le_pow_right (by decide : 0<(4:Nat)) (show 2≤2*(s.x+s.y+1) by omega)
  unfold Penta.Twin.warmup
  have g := Nat.le_mul_of_pos_left (Penta.Twin.capacity (s.x+s.y+1)-1)
    (show 0<d.A-10*d.F by omega)
  omega

theorem compiled (p : Two.CM.Table) (s : Two.CM.State) :
    mask (Penta.Pulse.input p s)=false :=
  warm Penta.Pulse.timing Penta.Pulse.wide
    (DoubleRelay.Bobbin.Universal.initial (Two.CM.program p) (Two.CM.start p s))

def first (w : Word) : Nat → Nat
  | 0 => 69
  | n+1 => target w n+1

variable (p : CTS.Program) (w : Word) (n : Nat)
def pulse := mark p w n (first w n)
def count := target w n-first w n
def trace := gate (seed p w)

theorem far : 69+2*n≤first w n := by
  cases n with
  | zero => exact Nat.le_refl _
  | succ n =>
    have g := descent w (rank w n+1)
    have h := key w n
    unfold rank base cap at g
    unfold tap rank base at h
    rw [first];omega

theorem enough : first w n≤target w n := by
  cases n with
  | zero =>
    have l := left w 0
    have h := key w 0
    rw [first];omega
  | succ n => exact ahead w (n+1)

theorem along (k : Nat) : Glide.next (pulse p w n) k=mark p w n (first w n+k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have := far w n
    rw [Glide.next,ih,carry _ _ _ _ (by omega),Nat.add_assoc]

theorem arrived : Glide.next (pulse p w n) (count w n)=mark p w n (target w n) := by
  rw [along,count,Nat.add_sub_of_le (enough w n)]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dusk.Dawn
