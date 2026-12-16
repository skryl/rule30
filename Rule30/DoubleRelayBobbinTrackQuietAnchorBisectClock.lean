import Rule30.DoubleRelayBobbinTrackQuietAnchorBisectBudget

/-! The two searches on the physical reference take
2K−66 complete cube queries or fewer. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Bisect
open HiddenTile.Ivy.Fifo (Word line)
open TrackBeacon (clock)
open Axis (Paint Sweep Anti side mass edges major minority)
open Square (stride power base curve vector gate labels surcharge packet Gate weight copies corner)
open Four (source)
open TrackReturn (bisect finds)
open Rotor.Front.Pair.Compass.Queue.Station (armed probe due guarded)
open Watched.Control.Motion.Vault.Ray (Report)
set_option Elab.async false

def k (n : Nat) := Square.span n
def short (n : Nat) := 272+112*n
def long (n : Nat) := 329+112*n
def pivot (n : Nat) := fast n (2^56) (short n) (long n) (power n) (curve n)
def probes (n : Nat) := queriesAt n (2^56) (short n) (long n) (power n) (curve n)
def settings (n : Nat) := gate n (curve n (pivot n))
def packets (n : Nat) :=
  let g := settings n
  labels n (curve n (pivot n)) g.j g.k g.a g.b
def tick (n : Nat) := base n+1+stride*pivot n-surcharge n (settings n)
def input (n : Nat) (w : Word) (x y : Bool) := packet (settings n) w x y
def result (n : Nat) (x y : Bool) := corner (settings n).a (settings n).b x y

theorem cost (n : Nat) : (probes n).length+66=2*k n := by
  rw [probes,count,k,short,long,Square.span]
  omega

theorem capacity (n : Nat) :
    pivot n≤2*power n ∧ (settings n).j≤n ∧ (settings n).k≤n ∧
    2^(n+1)≤32*((n+1)*((n+1)*(packets n).length)) := by
  have e : power n=2*2^56*2^(short n) := by
    rw [power,←Nat.pow_succ',←Nat.pow_add,short]
    congr 1
    omega
  obtain ⟨b,h⟩ := found n (Square.sweep n) (Square.second n) (Square.anti n)
    e (Nat.le_refl (2^(long n)))
  exact ⟨b,fits h⟩

theorem nodup (n : Nat) : (packets n).Nodup := List.Pairwise.filter _ (Axis.distinct n)

theorem budget (n : Nat) (u : Nat → Paint)
    (h : ∀i∈probes n,Same n (curve n i) (u i)) :
    pivot n=fast n (2^56) (short n) (long n) (power n) u ∧
    settings n=gate n (u (pivot n)) ∧
    packets n=labels n (u (pivot n)) (settings n).j (settings n).k (settings n).a (settings n).b :=
  sufficient h

variable {n : Nat} {w : Word} (l : w∈packets n)
include l

theorem label : w.length=n := (Square.four l).1

theorem fitting (x y : Bool) : age 0 (input n w x y)≤base n := by
  have e : (input n w x y).length+2≤Square.span n+98 := by
    rw [input,packet,Weave.length,Square.size,label l,Square.span]
    omega
  have t := Nat.pow_le_pow_right (by decide : 0<2) e
  have h := Station.bound (input n w x y)
  rw [Nat.pow_add] at t
  rw [age,Nat.pow_zero,Nat.one_mul,base]
  omega

theorem common (x y : Bool) :
    age 0 (input n w x y)+tick n=
      Axis.initial (Square.neutral (vector (settings n).j (settings n).k w x y))+base n+1+
      stride*pivot n := by
  have e := fitting l x y
  rw [input,Square.displaced,label l] at e
  rw [input,Square.displaced,label l,tick]
  omega

theorem odd : tick n%2=1 := by
  have e := common l true true
  rw [Axis.initial,age,age,Nat.pow_zero,Nat.one_mul,Nat.one_mul,base,Nat.pow_succ',
    stride,Nat.mul_assoc] at e
  omega

theorem capture (x y : Bool) :
    ray (board (input n w x y)) (k n+1) (tick n)=result n x y := by
  have e : ray (board (input n w x y)) (k n+1) (tick n)=
      clock.row (age 0 (input n w x y)+tick n) (clock.tap (k n+2)) := by
    rw [clock.add,show clock.P=1 by rfl,Nat.one_mul]
    rfl
  rw [e,common l]
  exact (Square.four l).2 x y

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Bisect
