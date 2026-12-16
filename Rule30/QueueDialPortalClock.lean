import Rule30.QueueDialPortalBranch

/-! A scale parameter generalizes the rank-only waiting rule to arbitrarily long continuation tapes. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Portal
open Pulse (Word)
open Fast (Clock raw shape)
open Ruler (frame)
open Flare.Focus.Path (live)
open Binary (age parse Move elapsed)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track (machine thin)
open DoubleRelay.Bobbin.Track.Timing (ten warning)
open QueueVeto.FuseTrack (Trial Ready)
open TrackSignal (atRank)
local notation "program" => TrackSignal.table
local notation "tapeAt" => HiddenTile.Ivy.Fifo.line
local notation "input" => Weave.input
set_option maxRecDepth 4200
set_option maxHeartbeats 180000
open ForwardLoom.B67.Parity (pair leaves tile stride)
local notation "vote" => ForwardLoom.Bobbin.Dispatch.parity
local notation "pulse" => ForwardLoom.B67.Parity.Pulse
local notation "fits" => ForwardLoom.B67.Parity.Fits
local notation "encode" => ForwardLoom.B67.Parity.code
local notation "zeros" => Track.Z


variable (U : Nat)

def dwell (k : Nat) := 2^k*(4*(U*k))
def stamp (k : Nat) (v : Word) := age k v+dwell U k
def probe (c : Clock) (m : Nat) (x : Row) (k : Nat) (v : Word) :=
  c.check x (stamp U k v) (Binary.bits c m k v)
def extra (k : Nat) := 2^k*(4*(U*(k+2)))
def cost (p : CTS.Program) (k : Nat) (b : Bool) (v : Word) := Binary.cost p k b v+extra U k
def Advances (c : Clock) (s : List Nat) (x : Row) (d : Nat) :=
  ∃k b v,probe U c s.sum x k (b::v)=true ∧ d=Binary.wait c s x k b v+extra U k

theorem step (p : CTS.Program) (k : Nat) (b : Bool) (v : Word) :
    stamp U k (b::v)+cost U p k b v=stamp U (k+1) (v++Binary.emit p k b) := by
  have y : dwell U k+extra U k=dwell U (k+1) := by
    rw [dwell,dwell,extra,Nat.pow_succ,Nat.mul_assoc (2^k),←Nat.mul_add]
    apply congrArg (fun t => 2^k*t)
    rw [Nat.mul_add U k 2,Nat.mul_add U k 1];omega
  rw [stamp,stamp,cost,←(Binary.crossed p k b v).2];omega

theorem digit (k : Nat) (u : Word) : ∃v,stamp U k u=age k v := by
  obtain ⟨v,g⟩ := Tempo.code (Binary.body u+2*(U*k))
  refine ⟨v,?_⟩
  rw [stamp,age,dwell,age,g,←Nat.mul_add];congr 1;omega

variable {c : Clock} {m j k n : Nat} {u v : Word}

theorem identify (h : stamp U j u%2^Binary.bits c m k v=stamp U k v%2^Binary.bits c m k v) : j=k := by
  obtain ⟨a,e⟩ := digit U j u
  obtain ⟨b,f⟩ := digit U k v
  rw [e,f] at h
  have t (r : Nat) (p : r≤k) :
      age j a%2^(r+1)=age k b%2^(r+1) := by
    have d : 2^(r+1)∣2^Binary.bits c m k v := Nat.pow_dvd_pow 2 (by unfold Binary.bits;omega)
    rw [←Nat.mod_mod_of_dvd (age j a) d,h,Nat.mod_mod_of_dvd _ d]
  rcases Nat.lt_trichotomy j k with z|z|z
  · have g := t j (by omega)
    have y := Nat.dvd_trans (Nat.pow_dvd_pow 2 z) (Binary.aligned k b)
    rw [Binary.digit,Nat.mod_eq_zero_of_dvd y] at g
    exact False.elim (Nat.ne_of_gt (Nat.two_pow_pos j) g)
  · exact z
  have g := t k (by omega)
  have y := Nat.dvd_trans (Nat.pow_dvd_pow 2 z) (Binary.aligned j a)
  rw [Binary.digit,Nat.mod_eq_zero_of_dvd y] at g
  exact False.elim (Nat.ne_of_gt (Nat.two_pow_pos k) g.symm)

theorem parsed (e : c.E+n=stamp U j u) (l : u.length≤Binary.capacity c m j) (k : Nat) (v : Word) :
    probe U c m (c.row n) k v=true ↔ j=k ∧ v=u := by
  rw [probe,c.test,e]
  constructor
  · intro h
    obtain rfl := identify U h
    exact (Binary.compare l).mp (Parity.cancel (Nat.two_pow_pos _) h)
  rintro ⟨rfl,rfl⟩;rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Portal
