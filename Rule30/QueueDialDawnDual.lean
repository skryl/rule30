import Rule30.QueueDialDawnPulse

/-! One fixed spatial XOR reads both plateaus. For any permitted delay there is exactly one high, on the rail chosen by the genuine head. -/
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

variable (p : CTS.Program) (w : Word) (n d : Nat) (b : Bool) (v : Word)
  (g : mask w=false) (y : flow p w n=b::v)
include g y

theorem dual (l : first w n≤d) (r : d≤target w n) (e : Bool) (u : Nat) (hu : u≤n+28) :
    listen (trace p w) (mark p w n d) (front w n) e u =
      (decide (d=target w n) && (b==e)) := by
  have f := far w n
  have z : n<d := by omega
  have a := balanced w d u (by omega)
  let q := clock w
  let j := rank w n+1
  let k := factor b e v
  have h : mark p w n d+front w n*lapsAt e+u = block (pad p w) d+(u+2^j*k) := by
    have c : age p w n+front w n*lapsAt e=2^j*k := measured p w n b v g y e
    unfold mark;omega
  have t := window p w n d z e u hu
  rw [h] at t
  have d₀ : offset w=0 := by rw [offset,g];rfl
  have key₀ : -↑(target w n)=q.tap j := key w n
  have upper : q.tap j< -↑d+12 := by omega
  rw [listen,h,trace,gate,←stream,replay p w _ _ t,east p w _ _ t,d₀,Nat.zero_add,
    q.periodic _ _ _ _ upper]
  rcases Nat.lt_or_eq_of_le r with r|r
  · have low : q.tap j< -↑d := by omega
    rw [q.periodic _ _ _ _ low,a,Bool.xor_self,decide_eq_false (Nat.ne_of_lt r),Bool.false_and]
  have low : -↑d=q.tap j := by omega
  rw [←a,low,q.stride,decide_eq_true r,Bool.true_and,show decide (k%2=1)=(b==e) from parity b e v]
  cases q.row u (q.tap j) <;> cases (b==e) <;> rfl

theorem quiet (k : Nat) (l : k<count w n) (e : Bool) (u : Nat) (hu : u≤n+28) :
    listen (trace p w) (Glide.next (pulse p w n) k) (front w n) e u=false := by
  unfold count at l
  rw [along,dual p w n _ b v g y (by omega) (by omega) e u hu,
    decide_eq_false (by omega : first w n+k≠target w n),Bool.false_and]

theorem active (e : Bool) (u : Nat) (hu : u≤n+28) :
    listen (trace p w) (Glide.next (pulse p w n) (count w n)) (front w n) e u=(b==e) := by
  rw [arrived,dual p w n _ b v g y (enough w n) (Nat.le_refl _) e u hu,decide_eq_true rfl,Bool.true_and]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dusk.Dawn
