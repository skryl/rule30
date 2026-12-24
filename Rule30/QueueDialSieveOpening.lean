import Rule30.QueueDialSieveQueue

/-! The first physical high at the receiver starts its outward
chaser. A marker returns when that chaser meets the scout. The
first command uses the second pulse after the marker, including
the case where the marker returns at tick zero. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Sieve
open Pulse (Word)
open Gong (release)
open Ripple (layer network wait label Stream Light)
local notation "root" => Beacon.code.row []
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 650000

def trace (x : Row) (d t : Nat) :=
  bit (Ripple.east (Orbit.localRow x d) d (d+t))

theorem physical (w : Word) : trace (Orbit.code.row w) (body w)=feed := by
  funext t
  rw [trace,Ripple.supplied]
  rfl

theorem restricted (x : Row) (d t : Nat) :
    trace x d t=none ∨ trace x d t=some 0 ∨ trace x d t=some 1 := binary _

theorem messages (t c : Nat) :
    feed t=some c ↔ ∃a i k,0<a ∧ t=6*a ∧ a=2^i*(2*k+1) ∧ c=if i%3=0 then 1 else 0 := by
  rw [feed,wire]
  constructor
  · intro h
    cases y : Ripple.input root t with
    | none => rw [y,bit] at h;contradiction
    | some v =>
      obtain ⟨a,p,l,f⟩ := (Ripple.arrival ..).mp y
      obtain ⟨i,k,g⟩ := Ruler.decompose a p
      rw [Ripple.light a i k g] at f
      obtain rfl := Option.some.inj f
      rw [y,bit] at h
      exact ⟨a,i,k,p,l,g,by split at h <;> split <;> simp_all⟩
  rintro ⟨a,i,k,p,l,g,rfl⟩
  have h := (Ripple.arrival t (i%3)).mpr ⟨a,p,l,Ripple.light a i k g⟩
  rw [h,bit];split <;> rfl

def marker (d u : Nat) :=
  ∃t,Orbit.meeting d t ∧ u=t+d+Orbit.west t

theorem opening (d u : Nat) : marker d u ↔ u=7*d := by
  simp only [marker,Orbit.contact]
  constructor
  · rintro ⟨t,rfl,h⟩;unfold Orbit.west at h;omega
  exact fun e => ⟨_,rfl,by unfold Orbit.west;omega⟩

def start (f : Stream) (d a : Nat) :=
  ∃t,marker d (d+t) ∧ wait f t 2 (6*a)

theorem begins (d a : Nat) : start feed d a ↔ a=d+2 := by
  have l : wait feed (6*d) 2 (6*a) ↔ a=d+2 := by
    have h := waited 0 (Ripple.date 0 d) 2 (6*a)
    rw [Ripple.counted (network 0)] at h
    simp only [net,Ripple.date,Nat.pow_zero,Nat.one_mul,Nat.zero_add] at h
    rw [h];omega
  constructor
  · rintro ⟨t,g,f⟩
    rw [opening] at g
    rw [show t=6*d by omega] at f;exact l.mp f
  exact fun e => ⟨6*d,(opening ..).mpr (by omega),l.mpr e⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Sieve
