import Rule30.PentaTollSwiftAddress

/-! The title of a slot and the side trit used for all three
children read at most two frames of digits. The period is fixed
by the alphabet and is independent of the input word. -/
namespace Rule30.Penta.Toll.Swift.Nine.Code
open Local
set_option Elab.async false

variable {α : Type} (c : Code α)

def window := c.depth+2+c.depth
def period := 9^c.window

theorem pos : 0<c.period := Nat.pow_pos (by decide)

theorem rootRange (a : α) : 0<c.root a ∧ c.root a<c.period := by
  have h := space (c.encode a).reverse
  rw [List.length_reverse,c.width] at h
  have b : 9^(c.depth+2) ≤ c.period :=
    Nat.pow_le_pow_right (by decide) (by unfold window;omega)
  rw [Nat.pow_add] at b
  unfold root
  omega

theorem climbLocal (d : Nat) (a : α) : Local d (fun j => c.climb d j a) := by
  induction d with
  | zero => intro j i;rfl
  | succ d ih =>
    intro j i
    have h := ih.trim j i
    have g := tap.extend (show 1≤d+1 by omega) j i
    dsimp only at h g ⊢
    rw [climb,climb,h,g]

theorem headerLocal : Local (c.depth+2) c.header := by
  intro j i
  have a := (bitsLocal c.depth).skip 2 j i
  have b := trit.trim.extend (show 1+1≤c.depth+2 by omega) j i
  have d := (bitsLocal c.depth).trim.extend (show c.depth+1≤c.depth+2 by omega) j i
  have e := (c.climbLocal (c.depth+1) (c.decode (bits c.depth (j/9)))).extend
    (show c.depth+1≤c.depth+2 by omega) j i
  dsimp only at a b d e
  rw [header,header,b,d,e]
  change bits c.depth ((j+9^(c.depth+2)*i)/81)=bits c.depth (j/81) at a
  rw [a]

theorem ageLocal : Local c.window c.age :=
  (distanceLocal (c.depth+1)).extend (by unfold window;omega)

theorem ageBound (j : Nat) : c.age j≤c.depth+1 := by
  have bound (d j : Nat) : distance d j≤d := by
    induction d generalizing j with
    | zero => exact Nat.le_refl _
    | succ d ih =>
      rw [distance]
      have := ih (j/9)
      split <;> omega
  exact bound _ _

/-- Unused addresses without a marker in the inspected digits
get a fixed fallback. This keeps the program periodic everywhere. -/
def address (j : Nat) :=
  if c.age j≤c.depth then c.label j else c.decode []
def tritAt (j : Nat) :=
  if c.age j≤c.depth then c.side j else 2

theorem sameStart {j : Nat} (l : c.age j≤c.depth) (i : Nat) :
    c.start (j+c.period*i)=c.start j := by
  have h := (c.headerLocal.skip (c.age j)).extend
    (show c.depth+2+c.age j≤c.window by unfold window;omega) j i
  rw [start,period,c.ageLocal j i];exact h

theorem sameAddress (j i : Nat) : c.address (j+c.period*i)=c.address j := by
  have a : c.age (j+c.period*i)=c.age j := c.ageLocal j i
  rw [address,address,a]
  split
  · rename_i l
    rw [label,label,a,c.sameStart l]
    exact (c.climbLocal _ _).extend (show c.age j≤c.window by unfold window;omega) j i
  rfl

theorem sameTrit (j i : Nat) : c.tritAt (j+c.period*i)=c.tritAt j := by
  have a : c.age (j+c.period*i)=c.age j := c.ageLocal j i
  rw [tritAt,tritAt,a]
  split
  · rename_i l
    rw [side,side,a,c.sameStart l]
  rfl

theorem tritBound (j : Nat) : c.tritAt j<3 := by
  rw [tritAt]
  split
  · exact c.sideBound j
  decide

theorem sameValid {j : Nat} (h : c.Valid j) (i : Nat) : c.Valid (j+c.period*i) := by
  have a : c.age (j+c.period*i)=c.age j := c.ageLocal j i
  rw [Valid,a,c.sameStart h.1,period,(bitsLocal _).extend
    (show c.age j≤c.window by have := h.1;unfold window;omega) j i]
  exact h

def route (n k : Nat) := c.period*n+3*k+c.tritAt (k/3)

theorem deliver {j i : Nat} (h : c.Valid j) (hi : i<3) (n : Nat) :
    c.Valid (c.route n (3*j+i)) ∧
    c.address (c.route n (3*j+i))=c.edge (c.address j) i := by
  obtain ⟨a,b⟩ := h.next hi
  rw [route,show (3*j+i)/3=j by omega,tritAt,if_pos h.1,
    show c.period*n+3*(3*j+i)+c.side j=c.child j i+c.period*n by unfold child;omega]
  rw [c.sameAddress,address,address,if_pos a.1,if_pos h.1]
  exact ⟨c.sameValid a n,b⟩

theorem increasing {k l : Nat} (h : k<l) (n : Nat) : c.route n k<c.route n l := by
  have := c.tritBound (k/3)
  unfold route
  omega

theorem later {n : Nat} (p : 0<n) (k : Nat) : k/3<c.route n k := by
  have := Nat.mul_pos c.pos p
  unfold route
  omega

end Rule30.Penta.Toll.Swift.Nine.Code
