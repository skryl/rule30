import Rule30.HiddenTileCurtainChoice

/-!
The short and middle pieces agree on their first six eastern
sites at every incoming phase. Their seventh bits differ. This
gives the two branches needed by the quiet suffix argument.
-/
namespace Rule30.HiddenTile.Curtain
open Pace Pace.Piece
open Balance (image)

def entry (m : Nat) := top m-26
def lower (m : Nat) (bs : List Piece) := entry m-↑(width bs)-6
def select (a : Bool) := if a then middle else short

def Printed (y : Row) (m : Nat) (bs : List Piece) :=
  Cold y (entry m) 0 bs ∧ Strip y (entry m) 26 0x2ad4

def copy (m : Nat) (bs : List Piece) : Row := fun i =>
  if i<entry m then (image 0 bs).testBit (i-(entry m-↑(width bs))).toNat
  else (0x2ad4:Nat).testBit (i-entry m).toNat

variable {x y : Row} {m p : Nat} {j : Int} {bs extra : List Piece} {a b : Bool}

theorem printed (m : Nat) (bs : List Piece) : Printed (copy m bs) m bs := by
  constructor
  · apply Balance.cold
    intro i hi
    rw [copy,if_pos (by omega),show (entry m-↑(width bs)+↑i-(entry m-↑(width bs))).toNat=i by omega]
  intro i _
  rw [copy,if_neg (by omega),show (entry m+↑i-entry m).toNat=i by omega]

theorem Printed.hot (h : Printed y m bs) : Hot y (entry m) bs := by
  refine ⟨h.1,0,by decide,?_⟩
  rw [show seam.width 0=26 by decide,show seam.value 0=0x2ad4 by decide]
  exact h.2

theorem trim (h : Cold y j p (bs++extra)) : Cold y j p bs := by
  induction bs generalizing j p with
  | nil => trivial
  | cons a bs ih =>
    rw [List.cons_append,Cold] at h
    exact ⟨h.1,ih h.2⟩

theorem Printed.trim (h : Printed y m (bs++extra)) : Printed y m bs := ⟨Curtain.trim h.1,h.2⟩

theorem prefixEq (f : Cold x j p bs) (g : Cold y j p bs)
    (i : Int) (l : j-↑(width bs)≤i) (r : i<j) : x i=y i := by
  rw [←List.append_nil bs] at f g
  have z := (Balance.strip f (i-(j-↑(width bs))).toNat (by omega)).trans
    (Balance.strip g _ (by omega)).symm
  rwa [show j-↑(width bs)+↑(i-(j-↑(width bs))).toNat=i by omega] at z

def bit (p : Nat) (a : Bool) (k : Nat) :=
  (body (select a) p).testBit (span (select a)-k)

theorem connector (p : Nat) (k : Nat) (lo : 1≤k) (hi : k≤7) :
    (bit p false k=bit p true k ↔ k≤6) := by
  have z : ∀ p : Fin 17, ∀ k : Fin 8, 1≤k.val →
      (bit p.val false k.val=bit p.val true k.val ↔ k.val≤6) := by decide +kernel
  have q := z ⟨p%17,by omega⟩ ⟨k,by omega⟩ lo
  dsimp only [bit,body] at q ⊢
  rwa [Nat.mod_mod] at q

theorem Printed.bitAt (h : Printed x m (bs++[select a])) (k : Nat) (lo : 1≤k) (hi : k≤7) :
    x (entry m-↑(width bs)-↑k)=bit (offset bs) a k := by
  have f := h.1.endOf
  rw [Nat.zero_add,Cold] at f
  have l : 7≤span (select a) := by cases a <;> decide
  rw [show entry m-↑(width bs)-↑k=entry m-↑(width bs)-↑(span (select a))+
    ↑(span (select a)-k) by omega,f.1 _ (by omega)]
  rfl

theorem shared (f : Printed x m (bs++[select a])) (g : Printed y m (bs++[select b]))
    (i : Int) (l : lower m bs≤i) (r : i<top m) : x i=y i := by
  by_cases t : entry m≤i
  · have z := (f.2 (i-entry m).toNat (by unfold entry at *;omega)).trans
      (g.2 _ (by unfold entry at *;omega)).symm
    rwa [show entry m+↑(i-entry m).toNat=i by omega] at z
  by_cases h : entry m-↑(width bs)≤i
  · exact prefixEq (trim f.1) (trim g.1) i h (by omega)
  unfold lower at l
  let k := (entry m-↑(width bs)-i).toNat
  have u : 1≤k ∧ k≤6 := by unfold k;omega
  have e := (connector (offset bs) k u.1 (by omega)).mpr u.2
  rw [show i=entry m-↑(width bs)-↑k by unfold k;omega,f.bitAt _ u.1 (by omega),
    g.bitAt _ u.1 (by omega)]
  cases a <;> cases b <;> first | rfl | exact e | exact e.symm

theorem apart (f : Printed x m (bs++[select false])) (g : Printed y m (bs++[select true])) :
    x (lower m bs-1)≠y (lower m bs-1) := by
  rw [show lower m bs-1=entry m-↑(width bs)-↑(7:Nat) by unfold lower;omega,
    f.bitAt _ (by decide) (by decide),g.bitAt _ (by decide) (by decide)]
  exact fun h => (by have := (connector (offset bs) 7 (by decide) (by decide)).mp h;omega)

end Rule30.HiddenTile.Curtain
