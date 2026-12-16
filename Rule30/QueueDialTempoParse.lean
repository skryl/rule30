import Rule30.QueueDialTempoAge

/-! Finite-band parsing disambiguates every live retimed tape and rank on an arbitrary physical clock. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Tempo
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
open Duplex (Good P block rank)


def width (c : Clock) (m k : Nat) (v : Word) := Binary.bits c m k v+56
def probe (c : Clock) (m : Nat) (x : Row) (k : Nat) (v : Word) :=
  c.check x (stamp k v) (width c m k v)

private theorem size (k : Nat) (v : Word) {n : Nat} (l : v.length≤n) :
    2*Binary.body v+5+4*charge k v<2^(n+59) := by
  have r := (Binary.bounds v).2
  have s := Nat.pow_le_pow_right (by decide : 0<2) l
  have g := limit k v
  unfold premium at g
  rw [Nat.pow_succ] at r
  rw [Nat.pow_add,show 2^59=576460752303423488 by decide]
  have := Nat.two_pow_pos n
  omega

variable {c : Clock} {m j k n : Nat} {u v : Word}

theorem identify (h : stamp j u%2^width c m k v=stamp k v%2^width c m k v) : j=k := by
  obtain ⟨a,e,_⟩ := represents j u
  obtain ⟨b,f,_⟩ := represents k v
  rw [e,f] at h
  have t (r : Nat) (p : r≤k) :
      age j a%2^(r+1)=age k b%2^(r+1) := by
    have d : 2^(r+1)∣2^width c m k v := Nat.pow_dvd_pow 2 (by unfold width Binary.bits;omega)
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

theorem compare (l : u.length≤Binary.capacity c m j) :
    stamp j u%2^width c m k v=stamp k v%2^width c m k v ↔ j=k ∧ v=u := by
  constructor
  · intro h
    obtain rfl := identify h
    rw [stamp,stamp,width,Binary.bits,Nat.add_assoc j,
      show max (Binary.capacity c m j) v.length+3+56=max (Binary.capacity c m j) v.length+59 by omega,
      Nat.pow_add,Nat.mul_mod_mul_left,Nat.mul_mod_mul_left,
      Nat.mod_eq_of_lt (size _ u (Nat.le_trans l (Nat.le_max_left _ _))),
      Nat.mod_eq_of_lt (size _ v (Nat.le_max_right _ _))] at h
    have b := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos j) h
    exact ⟨rfl,Binary.injective _ _ (faithful j _ _ b.symm)⟩
  rintro ⟨rfl,rfl⟩;rfl

theorem parsed (e : c.E+n=stamp j u) (l : u.length≤Binary.capacity c m j) (k : Nat) (v : Word) :
    probe c m (c.row n) k v=true ↔ j=k ∧ v=u := by
  rw [probe,c.test,e,compare l]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Tempo
