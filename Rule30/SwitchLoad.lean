import Rule30.SwitchReturn

/-!
A one-record program change preloads a single-site comparison.
At tick 11 of that record the two entire configurations agree
except for the low result. If selected, this is still the only
difference after the following rewrite.
-/
namespace Rule30.Switch
open Diagonal.Packets
open Ground (right)

def alter (p : Program) (k : Nat) (d : Bool) : Program :=
  fun j => if j=k then {p k with d:=d} else p j

theorem altered_tail (p : Program) (k : Nat) (d : Bool) :
    material (alter p k d) (k+1)=material p (k+1) := by
  apply suffix
  intro j
  rw [alter,if_neg (by omega)]

private theorem author (a b c d v : Bool) : ∀ j : Fin 18, 0<j.val →
    (guard a b c+pair v c).testBit j.val=(guard a b c+pair d c).testBit j.val := by
  decide +revert +kernel

theorem altered_head (p : Program) (k : Nat) (d : Bool) :
    Prefix 17 (material (alter p k d) k) (material p k) := by
  rw [unfold_material,unfold_material p k]
  intro i hi
  by_cases lo : i<0
  · let j := (i+18).toNat
    have e : j<18 := by unfold j;omega
    have a (s : Card) (q : Row) : stitch s q i=(writer s).testBit j := by
      have h : Packet.Has (stitch s q) (0-↑(18:Nat)) 18 (writer s) := built _ _ _ _
      rw [h _ e,show (0:Int)-↑(18:Nat)+j=i by unfold j;omega]
    rw [a,a,alter,if_pos rfl]
    exact author _ _ _ _ _ ⟨j,e⟩ (by change 0<j;unfold j;omega)
  exact (build_blank _ _ _ _ _ (by omega)).trans (build_blank _ _ _ _ _ (by omega)).symm

theorem altered_prefix (p : Program) (k : Nat) (d : Bool) (j n : Nat) (eq : j+n=k) :
    Prefix (24*n+17) (material (alter p k d) j) (material p j) := by
  induction n generalizing j with
  | zero =>
    rw [show j=k by omega]
    exact altered_head _ _ _
  | succ n ih =>
    have e : alter p k d j=p j := by rw [alter,if_neg (by omega)]
    rw [unfold_material,unfold_material p j,e,
      show 24*(n+1)+17=24+(24*n+17) by omega]
    exact (ih (j+1) (by omega)).stitched _

theorem altered_above (p : Program) (x : Bool) (k : Nat) (d : Bool) :
    Above (row (alter p k d) x) (row p x) (ray k-17) := by
  intro i hi
  rw [row,row,Forward.put,Forward.put,altered_prefix p k d 0 k (by omega) _ (by unfold ray at hi;omega)]

theorem altered_input (p : Program) (x : Bool) (k : Nat) (d : Bool) :
    eval (alter p k d) x k=eval p x k := by
  have a := (altered_above p x k d).forward (16*k) (ray k) (by omega)
  rwa [(execute _ _ _).input,(execute _ _ _).input] at a

theorem preload (p : Program) (x : Bool) (k : Nat) (d : Bool) :
    middle (alter p k d) x k =
      Forward.put (middle p x k) (ray k-18) (d ^^ !eval p x k) := by
  funext i
  have m := present (alter p k d) x k
  by_cases hi : ray k-18<i
  · rw [Forward.put,if_neg (by omega)]
    exact (altered_above _ _ _ _).forward _ _ (by omega)
  by_cases e : i=ray k-18
  · rw [e,Forward.put,if_pos rfl,m.bits.1,bank,altered_input,alter,if_pos rfl]
  rw [Forward.put,if_neg e]
  let l := i-(ray k-18)
  have h : l<0 := by unfold l;omega
  have a := m.tape l h
  have b := (present p x k).tape l h
  rw [show ray k-18+l=i by unfold l;omega,altered_tail,
      show (alter p k d k).e=(p k).e by simp [alter]] at a
  rw [show ray k-18+l=i by unfold l;omega] at b
  exact a.trans b.symm

/-- The bit immediately below the read bank is always high. -/
theorem Mid.guard_bit {r q : Row} {i : Int} {a b z e : Bool}
    (h : Mid r i a b z e q) : r (i-19)=true := by
  have w : (reader e).testBit 5=true := by cases e <;> decide
  rw [h.load 5 (by decide),show i-24+↑(5:Nat)=i-19 by omega] at w
  exact w

theorem isolated {r : Row} {i : Int} (a : r (i-1)=true) (b : r (i+1)=true) (u : Bool) :
    right (Forward.put r i u) 1=Forward.put (right r 1) i (!u) := by
  funext j
  have one (q : Row) : right q 1 j=localRule (q j) (q (j+1)) (q (j+2)) := by
    simpa [right,run] using Ground.step q 0 j
  rw [one]
  conv => rhs;rw [Forward.put,one]
  have m : i-1≠i := by omega
  have n : i+1≠i := by omega
  by_cases e : j=i
  · subst j
    simp [Forward.put,localRule,m,n,b]
  by_cases f : j+1=i
  · rw [show j=i-1 by omega,show i-1+2=i+1 by omega,b]
    simp [Forward.put,localRule,m,n,a,b]
  by_cases g : j+2=i
  · rw [show j+1=i-1 by omega,a]
    simp [Forward.put,localRule,m,n,a,b,e]
  simp [Forward.put,e,f,g]

theorem selected (p : Program) (x : Bool) (k : Nat) (d : Bool)
    (h : value p x k=true) :
    right (row (alter p k d) x) (16*k+12)=post p x k (!(d ^^ !eval p x k)) := by
  have m := present p x k
  have a : middle p x k (ray k-18-1)=true := by
    rw [show ray k-18-1=ray k-19 by omega];exact m.guard_bit
  have b : middle p x k (ray k-18+1)=true := by
    rw [show ray k-18+1=ray k-17 by omega,m.bits.2.1];exact h
  change right (row _ _) (16*k+11+1)=_
  rw [Ground.add]
  change right (middle _ _ _) 1=_
  rw [preload,isolated a b]
  rfl

end Rule30.Switch
