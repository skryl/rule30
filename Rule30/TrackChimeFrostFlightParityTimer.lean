import Rule30.TrackChimeFrostFlightParityMargin

/-! A one-in-nine scout and unit pursuer build a mirror.
One slow outbound trip and a unit reflection select the new
command. All times in this file omit the same input warmup. -/
namespace Rule30.TrackChime.Frost.Flight.Parity
open HiddenTile.Ivy.Fifo (Word)
open Online (At gapAt period)
set_option Elab.async false
set_option maxHeartbeats 500000

def trip (k X a c Y : Nat) :=
  ∃d t z,Online.travel a 9 d t ∧ Online.travel c 1 d t ∧
    X≤a ∧ t<z ∧ Online.travel X (8*k-1) d z ∧ Online.travel z 1 d Y

theorem duration (k X a c Y d : Nat) (p : 3≤k) (v : c=a+8*d)
    (l : X≤a) (g : c+d<X+23*d) :
    trip k X a c Y ↔ Y=X+8*k*d := by
  have e : d*(8*k-1)+d=8*k*d := by
    rw [←Nat.mul_succ,show (8*k-1).succ=8*k by omega,Nat.mul_comm]
  constructor
  · rintro ⟨m,t,z,a,b,_,_,h,r⟩
    rw [Online.distance] at a b h r
    rw [Nat.mul_one] at b r
    rw [show m=d by omega] at h r
    omega
  intro t
  refine ⟨d,c+d,X+d*(8*k-1),?_,?_,l,?_,?_,?_⟩
  · rw [Online.distance];omega
  · rw [Online.distance,Nat.mul_one]
  · have z := Nat.mul_le_mul_left d (show 23≤8*k-1 by omega)
    rw [Nat.mul_comm d 23] at z;omega
  · rw [Online.distance]
  rw [Online.distance,Nat.mul_one];omega

def delay (f : Stream) (hot : Bool) (i x k y : Nat) :=
  (k=0 ∧ y=x) ∨
    (3≤k ∧ ∃a c,Echo f hot i x a c ∧ trip k (2*x+i) a c (2*y+i))

variable {w u : Word} {n i : Nat} {b hot : Bool} {f : Stream}

theorem deferred (h : Feed w f) (g : Online.At w i (b::u) n) (l : mode w i n hot)
    (k y : Nat) (p : 3≤k) :
    (∃a c,Echo f hot i (direct i n b) a c ∧ trip k (2*direct i n b+i) a c (2*y+i)) ↔
      y=direct i n b+k*Online.period i (b::u) := by
  have bound (a c : Nat) (s : Echo f hot i (direct i n b) a c) :
      trip k (2*direct i n b+i) a c (2*y+i) ↔ y=direct i n b+k*Online.period i (b::u) := by
    obtain ⟨e,v,z⟩ := margin h g l s
    rw [duration _ _ _ _ _ _ p v e z,split,←Nat.mul_assoc _ 2,
      Nat.mul_comm (8*k) 2,Nat.mul_assoc 2,Nat.mul_comm 8 k,Nat.mul_assoc k]
    omega
  constructor
  · rintro ⟨a,c,v,t⟩
    exact (bound a c v).mp t
  intro r
  let U := Online.period i (b::u)
  let a := 4*U+i+2*(b::u).length-2*age w
  have v : Echo f hot i (direct i n b) a (a+2*U) := by
    rw [echo h g l]
    have q := periodSize g
    unfold a U
    omega
  exact ⟨_,_,v,(bound _ _ v).mpr r⟩

theorem delayed (h : Feed w f) (g : Online.At w i (b::u) n) (l : mode w i n hot)
    (a : Word) (y : Nat) :
    delay f hot i (direct i n b) (Snap.pack a) y ↔
      y=direct i n b+Snap.pack a*Online.period i (b::u) := by
  rcases Online.minimum a with p|p
  · rw [delay,p,Nat.zero_mul,Nat.add_zero];simp
  rw [delay,deferred h g l _ _ p]
  simp [p,show Snap.pack a≠0 by omega]

end Rule30.TrackChime.Frost.Flight.Parity
