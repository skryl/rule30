import Rule30.TwoSixCellDigit

/-!
Independent 17-site cones on a shared finite row. All flags appear
at offset 11 on tick one. Results appear at offset 8 on tick eight.
Even replacing flags independently on tick one leaves no ambiguity
as to which actions the output cells perform.
-/
namespace Rule30.Two.Six.Cell

abbrev Parts := Nat → Part

def origin (i : Nat) : Int := 17*i
def install (n : Nat) (v : Parts) : Row := fun j =>
  if 0≤j ∧ j<17*n then (v (j.toNat/17)).word.testBit (j.toNat%17) else false
def read (x : Row) (i : Nat) := x (origin i+8)
def pulse (x : Row) (i : Nat) := x (origin i+11)

def switch (x : Row) (n : Nat) (g : Nat → Bool) : Row := fun j =>
  if 0≤j ∧ j<17*n ∧ j%17=11 then g (j.toNat/17) else x j

variable {n i : Nat} {v : Parts}

theorem fits (v : Parts) (l : i<n) : Holds (install n v) (origin i) (v i) := by
  intro k r
  rw [install,if_pos (by unfold origin;omega),show (origin i+k).toNat/17=i by unfold origin;omega,
      show (origin i+k).toNat%17=k by unfold origin;omega]

theorem outside (n : Nat) (v : Parts) (j : Int) (h : j<0 ∨ 17*n≤j) :
    install n v j=false := by rw [install,if_neg (by omega)]

theorem wire (v : Parts) (l : i<n) :
    pulse (run (install n v) 1) i=(v i).flag := signal (fits v l)

theorem chosen (v : Parts) (l : i<n) :
    read (run (install n v) 8) i=(v i).output (v i).flag := output (fits v l)

theorem selected (v : Parts) (g : Nat → Bool) (l : i<n) :
    read (run (switch (run (install n v) 1) n g) 7) i=(v i).output (g i) := by
  apply forced (fits v l)
  intro k r
  rw [switch,show (origin i+1+k).toNat/17=i by unfold origin;omega]
  split <;> split <;> first | rfl | unfold origin at *;omega

def single (x : Row) (i : Nat) (b : Bool) : Row := fun j =>
  if j=origin i+11 then b else x j

theorem isolated (v : Parts) (b : Bool) (_l : i<n) {k : Nat} (a : k<n) :
    read (run (single (run (install n v) 1) i b) 7) k=
      (v k).output (if k=i then b else (v k).flag) := by
  apply forced (fits v a)
  intro j r
  by_cases e : j=10
  · subst j
    rw [single,if_pos rfl,show origin k+1+↑(10:Nat)=origin k+11 by omega,
      signal (fits v a)]
    simp only [show origin k+11=origin i+11 ↔ k=i by unfold origin;omega]
  rw [single,if_neg (show origin k+1+j≠origin i+11 by unfold origin;omega),if_neg e]

end Rule30.Two.Six.Cell
