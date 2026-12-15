import Rule30.TwoSixPilotSparse

/-!
A fixed four-label program separates equal-width inputs that agree
through arbitrarily many pilot bits. This is a precision obstruction
for ray readers, not a general obstruction for physical detectors.
-/
namespace Rule30.Two.Six.Pilot.Limit
open Ray (Table)
open Log (raw)

def table : Table 3 := fun q =>
  if q=0 then .decX 1 2
  else if q=1 then .decY 0 3
  else if q=2 then .halt
  else .incX 3

def start (x y : Nat) : Ray.State 3 := ⟨0,x,y⟩
def yes (k : Nat) := start k (k+1)
def no (k : Nat) := start (k+1) k
def HaltsHere := Halts (Two.step table) (Two.stopped table)

theorem next_iff {c : Ray.State 3} (h : ¬Two.stopped table c) :
    HaltsHere c ↔ HaltsHere (Two.step table c) := by
  constructor
  · rintro ⟨n,g⟩
    cases n with
    | zero => exact False.elim (h g)
    | succ n => exact ⟨n,g⟩
  rintro ⟨n,g⟩
  exact ⟨n+1,g⟩

theorem cycle (x y : Nat) :
    HaltsHere (start (x+1) (y+1)) ↔ HaltsHere (start x y) := by
  rw [next_iff ((by intro z;cases z) : ¬Two.stopped table (start (x+1) (y+1)))]
  change HaltsHere ⟨1,x,y+1⟩ ↔ _
  exact next_iff (c:=⟨1,x,y+1⟩) (by intro z;cases z)

theorem positive (k : Nat) : HaltsHere (yes k) := by
  induction k with
  | zero => exact ⟨1,rfl⟩
  | succ k ih => exact (cycle k (k+1)).mpr ih

theorem negative (k : Nat) : ¬HaltsHere (no k) := by
  induction k with
  | zero =>
    have g (x : Nat) : ¬ HaltsHere ⟨3,x,0⟩ := by
      rintro ⟨t,h⟩
      induction t generalizing x with
      | zero => exact ((by intro z;cases z) : ¬Two.stopped table ⟨3,x,0⟩) h
      | succ n ih => exact ih (x+1) h
    intro a
    exact g 0 ((next_iff (c:=⟨1,0,0⟩) (by intro z;cases z)).mp
      ((next_iff (c:=no 0) (by intro z;cases z)).mp a))
  | succ k ih => exact fun h => ih ((cycle (k+1) k).mp h)

theorem width_eq (k : Nat) :
    (Log.input table (yes k)).length=(Log.input table (no k)).length := by
  simp only [span,raw,Log.labels,List.length_append,List.length_replicate,Finite.initial,
    Six.width,yes,no,start]
  omega

theorem zeros {i k : Nat} (h : i<k) (a : Nat) : digit (a*Prime.pack k k) i=0 := by
  have e : Prime.pack k k=6^k := (Nat.mul_pow 2 3 k).symm
  rw [digit,e]
  obtain ⟨j,r⟩ := Nat.exists_eq_add_of_le (show i+1≤k from h)
  rw [r,Nat.pow_add,Nat.pow_succ,show a*(6^i*6*6^j)=6^i*(6*(a*6^j)) by ac_rfl,
    Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide)),Nat.mul_mod_right]

theorem zero_word {i k : Nat} (h : i<k) :
    Six.data (Finite.initial (yes k)).2 i=Six.data (Finite.initial (no k)).2 i := by
  simp only [Finite.initial,yes,no,start,Six.initial,Prime.incX,Prime.incY,zeros h]

theorem same_symbol {i k : Nat} (h : i<k+1) :
    (raw (Finite.initial (yes k)))[i]?.getD 7=(raw (Finite.initial (no k)))[i]?.getD 7 := by
  cases i with
  | zero => rfl
  | succ i =>
    have g := zero_word (show i<k by omega)
    have u : i<(Finite.initial (yes k)).2.length := by
      simp only [Finite.initial,Six.width,yes,start];omega
    have v : i<(Finite.initial (no k)).2.length := by
      simp only [Finite.initial,Six.width,no,start];omega
    rw [Six.data,Six.data,List.getElem?_eq_getElem u,List.getElem?_eq_getElem v] at g
    change (Finite.initial (yes k)).2[i]?.getD 7=(Finite.initial (no k)).2[i]?.getD 7
    rw [List.getElem?_eq_getElem u,List.getElem?_eq_getElem v]
    exact g

def common (k : Nat) := Ray.ROM.length 3 + 3*(k+1)

theorem enough (k : Nat) : common k≤(Log.input table (yes k)).length := by
  simp only [span,common,raw,Log.labels,List.length_append,List.length_replicate,
    Finite.initial,Six.width,yes,start]
  omega

theorem same_bit {i k : Nat} (h : i<common k) :
    (Log.input table (yes k))[i]'(Nat.lt_of_lt_of_le h (enough k))=
    (Log.input table (no k))[i]'(Nat.lt_of_lt_of_le h (by rw [←width_eq];exact enough k)) := by
  by_cases a : i<(Log.table table).length
  · simp only [Log.input,Log.bits,List.getElem_append_left a]
  have g : (Log.table table).length≤i := by omega
  have l : (i-(Log.table table).length)/3<k+1 := by
    unfold common at h
    rw [Log.header_length];omega
  simp only [Log.input,Log.bits,List.getElem_append_right g,List.getElem_ofFn,same_symbol l]

end Rule30.Two.Six.Pilot.Limit
