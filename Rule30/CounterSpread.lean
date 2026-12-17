import Rule30.CounterTrace

/-!
How to distinguish a new write from a difference that simply persists.
Use the frame moving west one site per tick. A split needs equal old
values and different new values on the same ray. A fixed number of
shortenings finds an interval on which all three differences are
constant if the entire gate has no split.
-/
namespace Rule30.CounterSpread
open Carrier

variable {x y : Row} {t d : Nat} {j : Int}

def gap (x y : Row) (j : Int) (t : Nat) := ray x t j ^^ ray y t j
def Split (x y : Row) (j : Int) (t : Nat) :=
  ray x t j = ray y t j ∧ ray x (t+1) j ≠ ray y (t+1) j

def Quiet (x y : Row) (j : Int) (t d : Nat) :=
  ∀ r : Nat, t ≤ r → r < t+d → ¬ Split x y j r

def Flat (x y : Row) (j : Int) (t d : Nat) :=
  ∀ r : Nat, t ≤ r → r ≤ t+d → gap x y j r = gap x y j t

def Zone (j i : Int) := j-2 ≤ i ∧ i ≤ j
def Change (x y : Row) (j : Int) (t : Nat) :=
  ∃ i : Int, Zone j i ∧ Split x y i t

theorem same : gap x y j t=false ↔ ray x t j=ray y t j := by
  unfold gap
  cases ray x t j <;> cases ray y t j <;> simp

theorem Quiet.short (h : Quiet x y j t d) {s e : Nat} (a : t≤s) (b : s+e≤t+d) :
    Quiet x y j s e :=
  fun r l u => h r (by omega) (by omega)

theorem Flat.short (h : Flat x y j t d) {s e : Nat} (a : t≤s) (b : s+e≤t+d) :
    Flat x y j s e :=
  fun r l u => (h r (by omega) (by omega)).trans (h s a (by omega)).symm

theorem Quiet.stays (h : Quiet x y j t d) (s k : Nat)
    (a : t≤s) (b : s+k≤t+d) (e : gap x y j s=false) :
    gap x y j (s+k)=false := by
  induction k with
  | zero => exact e
  | succ k ih =>
    rw [←Nat.add_assoc]
    exact same.mpr (Classical.byContradiction
      (fun f => h (s+k) (by omega) (by omega) ⟨same.mp (ih (by omega)),f⟩))

theorem Quiet.half (h : Quiet x y j t (2*d)) :
    ∃ s : Nat, t≤s ∧ s+d≤t+2*d ∧ Flat x y j s d := by
  by_cases f : ∃ r : Nat, t≤r ∧ r≤t+d ∧ gap x y j r=false
  · obtain ⟨r,l,u,p⟩ := f
    refine ⟨r,l,by omega,?_⟩
    intro a ha hb
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ha
    rw [p]
    exact h.stays r k l (by omega) p
  have all (r : Nat) (a : t≤r) (b : r≤t+d) : gap x y j r=true := by
    cases e : gap x y j r
    · exact False.elim (f ⟨r,a,b,e⟩)
    rfl
  exact ⟨t,by omega,by omega,fun r a b => (all r a b).trans (all _ (by omega) (by omega)).symm⟩

theorem three (h : ∀ r : Nat, t≤r → r<t+8*d → ¬Change x y j r) :
    ∃ s : Nat, t≤s ∧ s+d≤t+8*d ∧
      Flat x y (j-2) s d ∧ Flat x y (j-1) s d ∧ Flat x y j s d := by
  have q (i : Int) (e : Zone j i) : Quiet x y i t (8*d) :=
    fun r a b f => h r a b ⟨i,e,f⟩
  obtain ⟨u,a,b,g⟩ := ((q (j-2) (by unfold Zone;omega)).short
    (s:=t) (e:=2*(4*d)) (by omega) (by omega)).half
  obtain ⟨v,c,f,k⟩ := ((q (j-1) (by unfold Zone;omega)).short
    (s:=u) (e:=2*(2*d)) a (by omega)).half
  obtain ⟨w,l,m,p⟩ := ((q j (by unfold Zone;omega)).short
    (s:=v) (e:=2*d) (by omega) (by omega)).half
  exact ⟨w,by omega,by omega,g.short (by omega) (by omega),k.short l (by omega),p⟩

end Rule30.CounterSpread
