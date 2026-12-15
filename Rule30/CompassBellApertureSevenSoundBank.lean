import Rule30.CompassBellApertureSevenSoundParityFamily

/-! Prescribe a tap on many offsets at once. At a fixed
calibration, varying the period multiplier at bit j−v flips
an offset of valuation v. It preserves all offsets of higher
valuation. Every multiplier keeps the 533-site station spacing
and the complete Queue table. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound
open Rotor.Front.Pair.Compass.Queue
open ForwardLoom.Lens (factor)
open Frame (factorP)

structure Bank where
  ref : Fast.Clock
  j : Nat
  pivot : Nat
  last : Nat
  gap : Nat → Nat
  bit : Nat → Nat
  odd : Nat → Nat
  fixed : 2^(j+1)∣16*pivot
  small : ∀i≤last,bit i+4≤j
  rise : ∀i k,i<k → bit i<bit k
  scale : ∀i≤last,gap i=2^(bit i)*odd i
  uneven : ∀i≤last,odd i%2=1

namespace Bank

def gain (m : Nat) := factorP*factor m

theorem split (m r : Nat) : gain (m+r)=gain m+factorP*(16*r) := by
  rw [gain,gain,factor,factor,Nat.mul_add 16 m,←Nat.add_assoc,
    Nat.mul_add factorP (1+16*m)]

theorem constant (q : Fast.Clock) {j n r : Nat} (h : 2^(j+1)∣r) :
    q.row (n+r) (q.tap j)=q.row n (q.tap j) := by
  obtain ⟨a,rfl⟩ := h
  rw [Nat.pow_succ,Nat.mul_assoc,q.stride]
  simp

variable (u : Bank)

def phase := Balance.turn u.ref u.j (gain 0*u.pivot)
def probe (m x : Nat) := u.ref.row (u.phase+gain m*(u.pivot+x)) (u.ref.tap u.j)
def delta (i : Nat) := 2^(u.j-u.bit i-4)

theorem apart (m : Nat) :
    2^(u.j+1)∣factorP*(16*m)*u.pivot := by
  rw [Nat.mul_assoc, Nat.mul_right_comm 16 m]
  exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right_of_dvd u.fixed _) _

theorem base (m : Nat) : u.probe m 0=true := by
  rw [probe,Nat.add_zero,show gain m=gain 0+factorP*(16*m) from
    (congrArg gain (Nat.zero_add m)).symm.trans (split ..),
    Nat.add_mul,←Nat.add_assoc,constant u.ref (u.apart m)]
  exact Balance.high ..

theorem shift (m i x : Nat) (l : i≤u.last) :
    u.probe (m+u.delta i) x=
    u.ref.row (u.phase+gain m*(u.pivot+x)+factorP*2^(u.j-u.bit i)*x) (u.ref.tap u.j) := by
  have g : 16*u.delta i=2^(u.j-u.bit i) := by
    have := u.small i l
    rw [delta,show 16=2^4 by decide,←Nat.pow_add,show 4+(u.j-u.bit i-4)=u.j-u.bit i by omega]
  rw [probe,split,Nat.add_mul,Nat.mul_add (factorP*(16*u.delta i)),Nat.add_comm (_*u.pivot),
    ←Nat.add_assoc,←Nat.add_assoc,constant u.ref (u.apart _),g]

theorem inverse (m i : Nat) (l : i≤u.last) :
    u.probe (m+u.delta i) (u.gap i)=(!u.probe m (u.gap i)) := by
  have e : factorP*2^(u.j-u.bit i)*u.gap i=2^u.j*(factorP*u.odd i) := by
    have := u.small i l
    rw [u.scale _ l,Nat.mul_assoc factorP,←Nat.mul_assoc (2^_),←Nat.pow_add,
      Nat.sub_add_cancel (by omega),Nat.mul_left_comm]
  have a : (factorP*u.odd i)%2=1 := by
    rw [Nat.mul_mod,u.uneven _ l,Frame.factorEq]
  rw [u.shift _ _ _ l,e,u.ref.stride,a]
  simp [probe]

theorem stable (m i k : Nat) (a : i<k) (l : k≤u.last) :
    u.probe (m+u.delta i) (u.gap k)=u.probe m (u.gap k) := by
  rw [u.shift _ _ _ (by omega),probe]
  apply constant
  rw [u.scale k l,Nat.mul_assoc factorP,←Nat.mul_assoc (2^_),←Nat.pow_add]
  have := u.rise i k a
  exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right_of_dvd
    (Nat.pow_dvd_pow 2 (by omega)) _) _

end Bank
end Rule30.Watched.Control.Seven.Edge.Sound
