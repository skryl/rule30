import Rule30.QueueDialRangeSignal

/-! Distinct free words in a single plan produce distinct genuine
contact times and distinct first alarms. No enumeration of words
is needed in the installer or the proof. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Range
open Compass.Pulse (Word)

def weight (xs : Word) := Binary.age 0 (Train.input xs true)

private theorem residue (k a : Nat) (h : a%2=1) : (2^k*a)%2^(k+1)=2^k := by
  rw [Nat.pow_succ,Nat.mul_mod_mul_left,h,Nat.mul_one]

private theorem alignedOrder {k r a b : Nat} (p : a%2=1) (q : b%2=1)
    (e : 2^k*a=2^r*b) : k=r := by
  rcases Nat.lt_trichotomy k r with h|h|h
  · have z : 2^(k+1) ∣ 2^r*b := Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 h) _
    rw [←e] at z
    exact False.elim ((Nat.ne_of_gt (Nat.two_pow_pos k))
      ((residue k a p).symm.trans (Nat.mod_eq_zero_of_dvd z)))
  · exact h
  have z : 2^(r+1) ∣ 2^k*a := Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 h) _
  rw [e] at z
  exact False.elim ((Nat.ne_of_gt (Nat.two_pow_pos r))
    ((residue r b q).symm.trans (Nat.mod_eq_zero_of_dvd z)))

private theorem priceGap {a b : Nat} (l : a<b) : 2*price a<price b := by
  have g (r : Nat) : 2*price r<price (r+1) := by
    unfold price
    rw [show Train.pairs (r+1+1)=true::false::Train.pairs (r+1) by rfl]
    simp [Binary.body,Bool.toNat]
    omega
  induction b with
  | zero => omega
  | succ b ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with h|rfl
    · have := g b
      have := ih h
      omega
    exact g a

private theorem near {xs ys : Word} (l : xs.length=ys.length) :
    weight xs<2*weight ys := by
  have a := (Binary.bounds (Train.input xs true)).2
  have b := (Binary.bounds (Train.input ys true)).1
  rw [Train.length,Nat.pow_succ,Train.count,l] at a
  rw [Train.length,Train.count] at b
  unfold weight Binary.age
  omega

private theorem unequal {xs ys : Word} (l : xs.length=ys.length)
    (m : Train.ones xs<Train.ones ys) :
    weight xs*price (Train.ones ys) ≠ weight ys*price (Train.ones xs) := by
  have a := Nat.mul_lt_mul_of_pos_right (near l.symm) (positive (Train.ones xs))
  have b := Nat.mul_lt_mul_of_pos_left (priceGap m)
    (show 0<weight xs by unfold weight Binary.age;omega)
  rw [Nat.mul_assoc,←Nat.mul_left_comm] at a
  exact (Nat.ne_of_lt (Nat.lt_trans a b)).symm

variable {p : Plan} {xs ys : Word}

private theorem samePrice (u : Fits p xs) (v : Fits p ys)
    (e : multiple p xs*weight xs=multiple p ys*weight ys) :
    weight xs*price (Train.ones ys)=weight ys*price (Train.ones xs) := by
  have p0 : 0<13*p.budget := by have := p.odd;omega
  apply Nat.eq_of_mul_eq_mul_left p0
  calc
    _ = (multiple p xs*weight xs)*(price (Train.ones xs)*price (Train.ones ys)) := by
      rw [←exactMul p xs u];ac_rfl
    _ = (multiple p ys*weight ys)*(price (Train.ones xs)*price (Train.ones ys)) := by rw [e]
    _ = _ := by rw [←exactMul p ys v];ac_rfl

theorem uniquePhase (u : Fits p xs) (v : Fits p ys) (e : phase p xs=phase p ys) :
    xs=ys := by
  have odd (w : Word) (f : Fits p w) : (multiple p w*weight w)%2=1 := by
    rw [Nat.mul_mod,scaleOdd p w f]
    unfold weight Binary.age
    omega
  unfold phase rate Shift.scale at e
  rw [Nat.mul_assoc,Nat.mul_assoc (2^power p ys)] at e
  have h := alignedOrder (odd xs u) (odd ys v) e
  have l : xs.length=ys.length := by
    have a := u.1
    have b := v.1
    unfold power at h
    omega
  rw [h] at e
  have c := samePrice u v (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) e)
  have a : Train.ones xs=Train.ones ys := by
    rcases Nat.lt_trichotomy (Train.ones xs) (Train.ones ys) with g|g|g
    · exact False.elim (unequal l g c)
    · exact g
    exact False.elim (unequal l.symm g c.symm)
  rw [a] at c
  have d := Nat.eq_of_mul_eq_mul_right (positive _) c
  unfold weight Binary.age at d
  have z := Binary.injective (Train.input xs true) (Train.input ys true) (by omega)
  exact (Train.recover xs true).symm.trans ((congrArg Train.unpack z).trans (Train.recover ys true))

theorem uniqueDates (u : Fits p xs) (v : Fits p ys) (g : xs≠ys) :
    wait p xs≠wait p ys ∧ soundAt p xs≠soundAt p ys := by
  have q := mt (uniquePhase u v) g
  have a := fitsTime p xs u
  have b := fitsTime p ys v
  have c := contactDate p xs u
  have d := contactDate p ys v
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Range
