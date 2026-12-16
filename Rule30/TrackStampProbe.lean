import Rule30.TrackStampStrip

/-! Original Queue probe and exact repetitions on the unmodified
moving ray. A generated command has consumed the entire input. -/
namespace Rule30.TrackStamp
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Tower.Sentry.Canal
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open TrackBeacon (Word tip queue)
set_option Elab.async false
set_option maxRecDepth 5500

open Queue (body launch)
open Unison (elapsed tapeAt)

def probe (p : CTS.Program) (x : Word) (k m : Nat) :=
  elapsed p x k+unit k*(1+4*m)

structure Visit (p : CTS.Program) (x : Word) (k : Nat) (b : Bool) (u : Word) : Prop where
  consumed : x.length≤k
  current : tapeAt p x k=b::u

variable {p : CTS.Program} {x u : Word} {k : Nat} {b : Bool}

theorem Visit.stamp (v : Visit p x k b u) (m : Nat) :
    TrackStamp.stamp x (probe p x k m)=unit k*(body (b::u)+2+4*m) := by
  have a : body x+1=launch 0 x := by rw [Queue.formula,Nat.pow_zero,Nat.one_mul]
  rw [TrackStamp.stamp,a,probe,←Nat.add_assoc,Unison.absolute,Unison.date,v.current,
    Queue.formula,←show unit k=2^(3*k) from rfl,←Nat.mul_add]
  congr 1;omega

theorem Visit.twice (v : Visit p x k b u) (m : Nat) : unpack (probe p x k (2*m))=x := by
  apply generated (k:=k) (b:=b) (u:=u) (q:=m) v.consumed
  rw [v.stamp];congr 1;omega

theorem Visit.four (v : Visit p x k b u) (m : Nat) :
    analyse (probe p x k (4*m))=(k,b,body u+2*m) := by
  apply parsed v.consumed
  rw [v.stamp];congr 1;omega

def extract (d : Nat) :=
  let r := analyse d
  (unpack d,r.1,r.2.1::decode r.2.2)

theorem Visit.full (v : Visit p x k b u) (m : Nat) :
    extract (probe p x k (4*(4*unit u.length*m)))=(x,k,b::u) := by
  let q := 4*unit u.length*m
  have t := v.four q
  have a : unpack (probe p x k (4*q))=x := by
    rw [show 4*q=2*(2*q) by omega];exact v.twice _
  have g : 2*q=unit (u.length+1)*m := by
    rw [succ,Nat.mul_assoc]
    unfold q
    rw [Nat.mul_assoc]
    omega
  change extract (probe p x k (4*q))=_
  rw [extract,t,a,g]
  dsimp only
  rw [resumed]

theorem Visit.first (v : Visit p x k b u) :
    extract (probe p x k 0)=(x,k,b::u) := by simpa using v.full 0

theorem Visit.genuine (v : Visit p x k b u) (i : Nat) (h : i≤k) :
    tapeAt p x i≠[] := by
  intro g
  change (iterateSource CTS.next (CTS.initial p x) i).tape=[] at g
  have f := v.current
  change (iterateSource CTS.next (CTS.initial p x) k).tape=_ at f
  rw [show k=i+(k-i) by omega,Code.plus,Track.Timing.sticky g] at f
  cases f

end Rule30.TrackStamp
