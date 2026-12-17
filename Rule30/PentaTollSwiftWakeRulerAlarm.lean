import Rule30.PentaTollSwiftWakeRulerPath

/-!
At every date, the four-cell alarm on the finite seed is equivalent
to an actual high output on one of its gates. Each such output
triggers the same detector at arbitrarily late dates. The first high
packet gives the exact first alarm.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.ArrayGate
set_option Elab.async false
set_option maxHeartbeats 1600000

def depth (i : Nat) := 12*i+11
def high (w : List Inputs) (i : Nat) := ∃ p,w[i]?=some p ∧ p.out=true
def signal (w : List Inputs) := alarm (seed (data w))

variable {w : List Inputs} {i t : Nat} {p : Inputs}

theorem entry (w : List Inputs) (i : Nat) : data w i=w[i]? := by
  rw [data,if_neg (by omega),show (↑i:Int).toNat=i by omega]

theorem addr (i : Nat) : (↑(depth i):Int)=address i := by
  unfold address depth;omega

theorem exactSlot (w : List Inputs) (k m : Nat) :
    signal w (date k m) ↔ ∃ i,k=depth i ∧ high w i := by
  rw [signal,restored (clear w)]
  change mark (result (data w)) _ ↔ _
  rw [exactMarker]
  constructor
  · rintro ⟨i,p,e,h,v⟩
    have a : 0≤i := by
      unfold data at h
      split at h
      · contradiction
      omega
    refine ⟨i.toNat,by unfold address at e;unfold depth;omega,p,?_,v⟩
    rw [←entry,Int.toNat_of_nonneg a,h]
  rintro ⟨i,rfl,p,h,v⟩
  exact ⟨i,p,addr i,by rw [entry,h],v⟩

theorem each (w : List Inputs) (i m : Nat) :
    signal w (date (depth i) m) ↔ high w i := by
  rw [exactSlot]
  constructor
  · rintro ⟨j,e,a⟩
    have : j=i := by unfold depth at e;omega
    rwa [this] at a
  exact fun a => ⟨i,rfl,a⟩

theorem reading (h : w[i]?=some p) (m : Nat) :
    signal w (date (depth i) m) ↔ p.out=true := by
  simp [each,high,h]

theorem allDates (w : List Inputs) (t : Nat) :
    signal w t ↔ ∃ i m,t=date (depth i) m ∧ high w i := by
  constructor
  · intro a
    have l : 2<t := Nat.lt_of_not_le (fun b => early (clear w) b a)
    obtain ⟨k,m,rfl⟩ := covered l
    obtain ⟨i,rfl,h⟩ := (exactSlot w k m).mp a
    exact ⟨i,m,rfl,h⟩
  rintro ⟨i,m,rfl,h⟩
  exact (each w i m).mpr h

theorem late (w : List Inputs) (lo : Nat) :
    (∃ t,lo≤t ∧ signal w t) ↔ ∃ i,high w i := by
  constructor
  · rintro ⟨t,_,h⟩
    obtain ⟨i,m,_,v⟩ := (allDates w t).mp h
    exact ⟨i,v⟩
  rintro ⟨i,h⟩
  refine ⟨date (depth i) lo,?_,(each w i lo).mpr h⟩
  have e := Nat.le_mul_of_pos_left (2*lo+1) (Nat.two_pow_pos (depth i))
  unfold date;omega

theorem earliest (a : high w i) (h : ∀ j,j<i → ¬high w j) :
    signal w (2^(depth i)+2) ∧ ∀ t,t<2^(depth i)+2 → ¬signal w t := by
  constructor
  · simpa [date] using (each w i 0).mpr a
  intro t l b
  obtain ⟨j,m,rfl,v⟩ := (allDates w t).mp b
  have ij := Nat.le_of_not_lt (fun e => h j e v)
  have s : 2^(depth i)≤2^(depth j) :=
    Nat.pow_le_pow_right (by decide) (by unfold depth;omega)
  have r := Nat.le_mul_of_pos_right (2^(depth j)) (show 0<2*m+1 by omega)
  unfold date at l;omega

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.ArrayGate
