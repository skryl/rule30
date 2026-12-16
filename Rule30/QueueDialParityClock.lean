import Rule30.QueueDialParityVote

/-! A uniform rank-only dwell leaves the original finite band size and voltage periods unchanged. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Parity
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
local notation "payload" => Duplex.P
local notation "image" => Track.emit payload


def unit := 72057594037927936
def dwell (k : Nat) := 2^k*(4*unit*k)
def stamp (k : Nat) (v : Word) := age k v+dwell k
def probe (c : Clock) (m : Nat) (x : Row) (k : Nat) (v : Word) :=
  c.check x (stamp k v) (Binary.bits c m k v)
def extra (k : Nat) := 2^k*(4*unit*(k+2))
def cost (p : CTS.Program) (k : Nat) (b : Bool) (v : Word) := Binary.cost p k b v+extra k
def Advances (c : Clock) (s : List Nat) (x : Row) (d : Nat) :=
  ∃k b v,probe c s.sum x k (b::v)=true ∧ d=Binary.wait c s x k b v+extra k

theorem step (p : CTS.Program) (k : Nat) (b : Bool) (v : Word) :
    stamp k (b::v)+cost p k b v=stamp (k+1) (v++Binary.emit p k b) := by
  have y : dwell k+extra k=dwell (k+1) := by
    rw [dwell,dwell,extra,Nat.pow_succ,Nat.mul_assoc (2^k),←Nat.mul_add]
    apply congrArg (fun t => 2^k*t)
    unfold unit;omega
  rw [stamp,stamp,cost,←(Binary.crossed p k b v).2];omega

theorem cancel {m a b r : Nat} (p : 0<m) (h : (a+r)%m=(b+r)%m) : a%m=b%m := by
  have d (z : Nat) : z%m=((z+r)%m+(m-r%m))%m := by
    rw [Nat.mod_add_mod,Nat.add_assoc,←Nat.add_mod_mod z,←Nat.mod_add_mod r m,
      Nat.add_sub_of_le (Nat.le_of_lt (Nat.mod_lt _ p)),Nat.mod_self,Nat.add_zero]
  rw [d a,h,←d b]

theorem digit (k : Nat) (u : Word) : ∃v,stamp k u=age k v := by
  obtain ⟨v,g⟩ := Tempo.code (Binary.body u+2*unit*k)
  refine ⟨v,?_⟩
  rw [stamp,age,dwell,age,g,←Nat.mul_add];congr 1;unfold unit;omega

variable {c : Clock} {m j k n : Nat} {u v : Word}

theorem identify (h : stamp j u%2^Binary.bits c m k v=stamp k v%2^Binary.bits c m k v) : j=k := by
  obtain ⟨a,e⟩ := digit j u
  obtain ⟨b,f⟩ := digit k v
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

theorem parsed (e : c.E+n=stamp j u) (l : u.length≤Binary.capacity c m j) (k : Nat) (v : Word) :
    probe c m (c.row n) k v=true ↔ j=k ∧ v=u := by
  rw [probe,c.test,e]
  constructor
  · intro h
    obtain rfl := identify h
    exact (Binary.compare l).mp (cancel (Nat.two_pow_pos _) h)
  rintro ⟨rfl,rfl⟩;rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Parity
