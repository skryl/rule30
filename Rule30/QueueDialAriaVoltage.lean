import Rule30.QueueDialAriaPhase

/-! At a raw head sample and every echo the voltage is the logical bit. The strict eastern half-line is independent of the tape being sampled. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Aria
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
open Cantor (layout boost pace count address slot bundle delay row stride crossing)
open TrackSignal.West (Contact PairHit)


variable (P w : Word) (h j : Nat) (p : Int)
def swift := lane P w h j p
def gauge :=
  Cantor.scaled (layout P w h).runner (boost P w h)
    (slot j (swift P w h j p)+pace P w h*preload h j) 0
    (layout P w h).runner.d (Int.le_refl _)
def stamp (v : Word) (k : Nat) := showAt P w h j (swift P w h j p) v+4*stride P w h j*k
def picture (v : Word) (k : Nat) := frame (row P w h) (stamp P w h j p v k)
def volts (v : Word) (k : Nat) := picture P w h j p v k (address P w h j)

theorem gaugeTap : (gauge P w h j p).tap (j+1)=address P w h j :=
  Cantor.shared _ _ _ _ _ _ _

private theorem scaledPath (q : Seal.Layout) (b t s u : Nat) :
    (Cantor.scaled q.runner b (t+Cantor.speed b q*s) 0 q.runner.d (Int.le_refl _)).row u=
      frame q.board (t+Cantor.speed b q*(s+u)) := by
  change frame (frame q.board (t+Cantor.speed b q*s)) (Cantor.speed b q*u)=_
  rw [←Ruler.add,Nat.mul_add,Nat.add_assoc]

theorem rowAt (v : Word) (k : Nat) :
    picture P w h j p v k=(gauge P w h j p).row (2^(j+1)*(Binary.body v+3+2*k)) := by
  have z : 2^(j+1)*(Binary.body v+3+2*k)=age j v+2^j+2^j*4*k := by
    rw [Nat.pow_succ,Nat.mul_assoc,age,←Nat.mul_succ (2^j),Nat.mul_assoc (2^j) 4,←Nat.mul_add]
    congr 1;omega
  have g : (gauge P w h j p).row (2^(j+1)*(Binary.body v+3+2*k))=
      frame (layout P w h).board (slot j (swift P w h j p)+pace P w h*
        (preload h j+2^(j+1)*(Binary.body v+3+2*k))) :=
    scaledPath (layout P w h) (boost P w h) _ _ _
  rw [g,picture,Cantor.installed,stamp,showAt,z,←Nat.add_assoc (preload h j),←Nat.add_assoc (preload h j),
      Nat.mul_add _ _ (2^j*4*k),stride,←Nat.mul_assoc (pace P w h) _ k,←Nat.mul_assoc (pace P w h) _ 4,
      Nat.mul_comm 4,Nat.add_assoc]

theorem fixedEast (v : Word) (k : Nat) (i : Int) (r : address P w h j<i) :
    picture P w h j p v k i=(gauge P w h j p).x i := by
  rw [rowAt]
  have d := (gauge P w h j p).periodic 0 (j+1) (Binary.body v+3+2*k) i
    (by rw [gaugeTap];exact r)
  rwa [Nat.zero_add,Clock.zero] at d

theorem bias (v : Word) (k : Nat) :
    volts P w h j p v k=((gauge P w h j p).x (address P w h j) ^^ v.headD true) := by
  have q := (gauge P w h j p).stride 0 (j+1) (Binary.body v+3+2*k)
  rw [Nat.zero_add,Clock.zero,gaugeTap] at q
  have z : decide ((Binary.body v+3+2*k)%2=1)=v.headD true := by
    cases v with
    | nil => simp [Binary.body]
    | cons b v => cases b <;> simp [Binary.body] <;> omega
  rw [volts,rowAt,q,z]

theorem issued (l : j≤h) :
    picture P w h j p ten 0=frame (row P w h) (moment P w h j p) := by
  rw [picture,stamp,Nat.mul_zero,Nat.add_zero,(sense _ _ _ _ _ ten l).mpr rfl];rfl

theorem biasAt (l : j≤h) :
    (gauge P w h j p).x (address P w h j)=(!Flare.bit p) := by
  have a : volts P w h j p ten 0=Flare.bit p := by
    rw [volts,issued P w h j p l]
    exact atPoint P w h j p l
  rw [bias,show ten.headD true=true from rfl,Bool.xor_true] at a
  rw [←a,Bool.not_not]

theorem direct (l : j≤h) (r : Flare.bit p=true) (v : Word) (k : Nat) :
    volts P w h j p v k=v.headD true := by
  rw [bias,biasAt P w h j p l,r,Bool.not_true,Bool.false_xor]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Aria
