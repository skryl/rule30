import Rule30.CompassTritPack

/-!
The first d ternary digits hold the complemented low register Y.
The remaining digits hold X. A carry out of all d digits increments
X and reloads Y. Division by three is a separate edge operation.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Trit
open Gray (Words)

def base (d : Nat) := 3^d
def combine (d : Nat) (u : Words) := base d*u.x+(base d-1-u.y)
def decode (d c : Nat) : Words := ⟨c/base d,base d-1-c%base d⟩
def registers (d n : Nat) := decode d (code n)
def advance (d : Nat) (u : Words) : Words :=
  if u.y=0 then ⟨u.x+1,base d-1⟩ else ⟨u.x,u.y-1⟩

theorem positive (d : Nat) : 0<base d := Nat.pow_pos (by decide)

theorem bounded (d c : Nat) : (decode d c).y<base d := by
  have := positive d
  rw [decode]
  dsimp only
  omega

theorem decodes {d : Nat} {u : Words} (h : u.y<base d) : decode d (combine d u)=u := by
  have p : base d-1-u.y<base d := by omega
  rw [decode,combine,Nat.mul_add_div (positive d),Nat.div_eq_of_lt p,Nat.add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt p,show base d-1-(base d-1-u.y)=u.y by omega]

theorem unique (d c : Nat) : combine d (decode d c)=c := by
  have p := Nat.mod_lt c (positive d)
  rw [combine,decode]
  dsimp only
  rw [show base d-1-(base d-1-c%base d)=c%base d by omega,Nat.div_add_mod]

theorem adds {d : Nat} {u : Words} (h : u.y<base d) :
    combine d (advance d u)=combine d u+1 ∧ (advance d u).y<base d := by
  rw [advance]
  split
  · rename_i a
    simp only [combine,Nat.mul_succ,a]
    omega
  simp only [combine]
  omega

theorem increments (d c : Nat) : decode d (c+1)=advance d (decode d c) := by
  obtain ⟨a,b⟩ := adds (bounded d c)
  rw [unique] at a
  rw [←a,decodes b]

theorem carry (d c : Nat) : (decode d c).y=0 ↔ 3^d ∣ c+1 := by
  have a := Nat.mod_lt c (positive d)
  have b : (c+1)%base d=(c%base d+1)%base d := by
    conv => lhs;rw [←Nat.div_add_mod c (base d),Nat.add_assoc,Nat.mul_add_mod]
  change base d-1-c%base d=0 ↔ base d ∣ c+1
  constructor
  · intro h
    apply Nat.dvd_of_mod_eq_zero
    rw [b,show c%base d+1=base d by omega,Nat.mod_self]
  intro h
  have v := Nat.mod_eq_zero_of_dvd h
  rw [b] at v
  by_cases q : c%base d+1<base d
  · rw [Nat.mod_eq_of_lt q] at v;omega
  omega

end Rule30.Rotor.Front.Pair.Compass.Trit
