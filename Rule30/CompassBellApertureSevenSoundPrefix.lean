import Rule30.CompassBellApertureSevenSoundPeriodScan

/-! Reference phase changes cannot erase the initial tape. The
low digits of the rank still recover the entire neutral prefix. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Later
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Queue renaming launch → ignite
open SparseTag

def value (xs : Bits) (n : Nat) (b : Bool) :=
  turn xs.length n (dial xs n)+Tide.entry xs n b
def low (p : Nat) := 2^(42*p)
def idAt (xs : Bits) := ignite 0 (Tide.pads xs)

theorem remembered (xs : Bits) (n : Nat) (b : Bool) :
    value xs n b%low xs.length=idAt xs%low xs.length := by
  have g : low xs.length∣turn xs.length n (dial xs n) := by
    unfold turn low Tide.gap
    rw [Nat.mul_assoc]
    exact Nat.dvd_mul_right _ _
  rw [value,Nat.add_mod,Nat.mod_eq_zero_of_dvd g,Nat.zero_add,Nat.mod_mod,
    Tide.entry,Tide.raw,added,Rotor.Front.Pair.Compass.Queue.limit,Tide.width,Nat.zero_add,
    show 3*(14*xs.length)=42*xs.length by omega,low,Nat.mul_add_mod_self_left]
  rfl

theorem bounds (xs : Bits) : 0<idAt xs ∧ idAt xs≤low xs.length := by
  have h := Rotor.Front.Pair.Compass.Queue.range 0 (Tide.pads xs)
  rw [Rotor.Front.Pair.Compass.Queue.limit,Tide.width,Nat.zero_add,
    show 3*(14*xs.length)=42*xs.length by omega] at h
  exact h

private theorem unique {a b m : Nat} (ha : 0<a ∧ a≤m) (hb : 0<b ∧ b≤m)
    (e : a%m=b%m) : a=b := by
  rcases Nat.lt_or_eq_of_le ha.2 with u|rfl <;> rcases Nat.lt_or_eq_of_le hb.2 with v|v
  · rwa [Nat.mod_eq_of_lt u,Nat.mod_eq_of_lt v] at e
  · rw [v,Nat.mod_self,Nat.mod_eq_of_lt u] at e;omega
  · rw [Nat.mod_self,Nat.mod_eq_of_lt v] at e;omega
  exact v.symm

theorem headers {xs ys : Bits} (l : xs.length=ys.length)
    (g : idAt xs%low xs.length=idAt ys%low ys.length) : xs=ys := by
  have b := bounds xs
  rw [l] at g b
  have e := unique b (bounds ys) g
  have a : Tide.pads xs=Tide.pads ys := by
    apply (Fast.comparison 0 _ _).mp
    rw [show ignite 0 (Tide.pads xs)=ignite 0 (Tide.pads ys) from e]
  have k : Tide.raw xs 0 false=Tide.raw ys 0 false := by rw [Tide.raw,Tide.raw,a]
  rw [←Tide.recover xs 0 false,k,Tide.recover]

theorem cancel {s a b m : Nat} (l : 0<m) (h : (s+a)%m=(s+b)%m) : a%m=b%m := by
  let t := m*s-s
  have e : t+s=m*s := Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ l)
  have g := congrArg (fun k => (t+k)%m) h
  dsimp only at g
  rw [Nat.add_mod_mod,Nat.add_mod_mod,←Nat.add_assoc,←Nat.add_assoc,e,
    Nat.mul_add_mod_self_left,Nat.mul_add_mod_self_left] at g
  exact g

theorem recovered {xs ys : Bits} (n : Nat) {b c : Bool} (l : xs.length=ys.length)
    (h : value xs n b%2^count xs.length n=value ys n c%2^count xs.length n) :
    xs=ys ∧ b=c := by
  have d : low xs.length ∣ 2^count xs.length n :=
    Nat.pow_dvd_pow 2 (by unfold count Tide.address Tide.index;omega)
  have u := congrArg (fun i => i%low xs.length) h
  dsimp only at u
  rw [Nat.mod_mod_of_dvd _ d,Nat.mod_mod_of_dvd _ d,remembered,l,remembered,←l] at u
  have e : xs=ys := headers l (by rw [←l];exact u)
  subst ys
  have g : Tide.entry xs n b=Tide.entry xs n c := by
    rw [value,value] at h
    rw [←Nat.mod_eq_of_lt (short xs n b),←Nat.mod_eq_of_lt (short xs n c)]
    exact cancel (Nat.two_pow_pos _) h
  have f : Tide.raw xs n b=Tide.raw xs n c := by
    apply (Fast.comparison 0 _ _).mp
    rw [show ignite 0 (Tide.raw xs n b)=ignite 0 (Tide.raw xs n c) from g]
  have v := Tide.source xs n b
  rw [f,Tide.source] at v
  exact ⟨rfl,Bool.eq_iff_iff.mpr v.symm⟩

end Rule30.Watched.Control.Seven.Edge.Sound.Later
