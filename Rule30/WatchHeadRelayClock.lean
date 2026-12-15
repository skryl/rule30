import Rule30.WatchHeadRelayOuter

/-!
The common cadence depends only on input length and the number
of control slots. It covers both active copies and preserves the
socket phase. Within a cadence the selected crossing offset varies.
-/
namespace Rule30.HeadRelay
open Rotor.Front.Pair.Compass.Pulse (Word)
open Plan (Target)
open HeadRom (Deck)
open Ruler (frame)

def exponent (p : Target) (u : Word) :=
  depth (length p)+4+HeadBeacon.order (payload p u).length
def cadence (p : Target) (u : Word) := HeadBeacon.pace (exponent p u)
def power (p : Target) (u : Word) := 4*exponent p u+5
def factor (p : Target) (u : Word) := 16^(exponent p u-HeadBeacon.index (track p))
def offset (m j : Nat) := delay m (j%m)
def age (p : Target) (u : Word) (j s : Nat) :=
  cadence p u*s+offset (length p) j+1
def view (p : Target) (u : Word) (d : Deck) (j s : Nat) := frame (seed p u d) (age p u j s)

theorem uniform {p q : Target} {u v : Word} (e : length p=length q)
    (l : u.length=v.length) : cadence p u=cadence q v := by
  rw [cadence,cadence,exponent,exponent,payloadLength,payloadLength,e,l]

theorem boundIndex (z : Word) : HeadBeacon.index z≤HeadBeacon.width z := by
  have h (n : Nat) : HeadBeacon.seek z n≤n := by
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih => rw [HeadBeacon.seek];split <;> omega
  exact h _

theorem multiplier (p : Target) (u : Word) :
    cadence p u=HeadBeacon.period (track p)*factor p u := by
  have h := boundIndex (track p)
  rw [HeadBeacon.width,trackLength] at h
  have e : HeadBeacon.index (track p)≤exponent p u := by unfold exponent depth;omega
  rw [cadence,HeadBeacon.period,factor,HeadBeacon.pace,HeadBeacon.pace,
    Nat.mul_assoc,←Nat.pow_add,Nat.add_sub_of_le e]

theorem two (p : Target) (u : Word) : cadence p u=2^power p u := HeadBeacon.power _

theorem sufficient (p : Target) (u : Word) :
    HeadBeacon.order (payload p u).length<power p u := by unfold power exponent;omega

theorem granularity (p : Target) (u : Word) :
    HeadBeacon.order (capacity (length p))≤HeadBeacon.order (payload p u).length :=
  orderMono (by rw [payloadLength];omega)

theorem modulus (p : Target) (u : Word) :
    2^(payload p u).length ∣ cadence p u := by
  rw [two]
  exact Nat.pow_dvd_pow _ (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_of_lt (sufficient p u)))

theorem first (m : Nat) : offset m 0=0 := by rw [offset,Nat.zero_mod,start]

theorem limit {m : Nat} (l : 0<m) (j : Nat) :
    offset m j<HeadBeacon.half (capacity m) := previous (Nat.mod_lt j l)

theorem short (p : Target) (u : Word) (j : Nat) :
    offset (length p) j<cadence p u := by
  rw [two]
  exact Nat.lt_of_lt_of_le (limit (live p) _)
    (Nat.pow_le_pow_right (by decide) (Nat.le_trans (granularity p u) (Nat.le_of_lt (sufficient p u))))

theorem phaseTime (p : Target) (u : Word) (j s : Nat) :
    (age p u j s)%30=(32*s+1)%30 := by
  have g : offset (length p) j%30=0 := (mark (Nat.mod_lt j (live p))).2
  have e : (cadence p u*s)%30=(32*s)%30 := by
    rw [Nat.mul_mod,Nat.mul_mod 32,cadence,HeadBeacon.samePhase]
  rw [age];omega

theorem aperture (p : Target) (u : Word) (d : Deck) (j s : Nat)
    (r : Int) (a : -↑(depth (length p))-4≤r) :
    view p u d j s r=panel p d (factor p u*s) (j%length p) r := by
  rw [view,inner _ _ _ _ _ a,panel,HeadBeacon.live,←Ruler.add,
    age,multiplier,Nat.mul_assoc,offset]
  rw [Nat.add_right_comm _ (delay _ _) 1]

theorem upper (p : Target) (u : Word) (d : Deck) (j s : Nat)
    (r : Int) (a : 0≤r) : view p u d j s r=HeadRom.live d s r := by
  rw [view,inner _ _ _ _ _ (by omega),HeadBeacon.upper _ _ _ _ a,HeadRom.live,
    HeadRom.reduce (by decide) (HeadRom.reset d) _ _ a,
    HeadRom.reduce (by decide) (HeadRom.reset d) (32*s+1) _ a,phaseTime]

end Rule30.HeadRelay
