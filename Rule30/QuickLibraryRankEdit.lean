import Rule30.QuickLibraryRankChain

/-!
The unaltered runs have no interventions. Here a separate comparison
reverses one literal written bit, even when the compared scan may
have started before the edit. All the preceding comparisons still
agree. The altered record is the first disagreement.
-/
namespace Rule30.Quick.Seven.Library.Rank
open Braid Seal Courier

def changeAt (x : Row) (v : Int) (w t : Nat) :=
  if t<w then moving x t else moving (Seal.edit (moving x w) v) (t-w)

def compareRay (f : Nat → Row) (j : Int) (n m : Nat) (v : Int) :=
  f ((2*m+2)*periodAt n+contact j v) v ^^ nominal (residue j v)

def Stops (f : Nat → Row) (j : Int) (n m : Nat) (v : Int) :=
  (∀ z, v<z → z≤j-65 → compareRay f j n m z=false) ∧
  compareRay f j n m v=true

variable {x y : Row} {j r u v : Int} {n k m : Nat} {p q : Plan} {s t : Keys}

theorem ordinary (x : Row) (j : Int) (n m : Nat) (r : Int) :
    compareRay (moving x) j n m r=flag (launch x n m) j r := by
  rw [compareRay,flag,launch,Courier.visit,moving_add]

theorem higher (x : Row) (v : Int) (w t : Nat) : Upper v (changeAt x v w t) (moving x t) := by
  unfold changeAt
  split
  · exact fun _ _ => rfl
  next h =>
    have z : Upper v (Seal.edit (moving x w) v) (moving x w) := fun _ _ => if_neg (by omega)
    have a := above z (t-w)
    rw [←moving_add,Nat.add_sub_of_le (by omega)] at a
    exact a

theorem altered (x : Row) (v : Int) (w t : Nat) (le : w≤t) :
    changeAt x v w t v=(!moving x t v) := by
  have e : Upper v (Seal.edit (moving x w) v) (moving x w) := fun _ _ => if_neg (by omega)
  have a : moving (Seal.edit (moving x w) v) (t-w) v≠moving (moving x w) (t-w) v :=
    fun g => (Seal.edit_exact _ _ _).mpr rfl ((invariant e _).mp g)
  rw [←moving_add,Nat.add_sub_of_le le] at a
  rw [changeAt,if_neg (by omega)]
  exact (show ∀ a b : Bool, a≠b → a=(!b) by decide) _ _ a

theorem behind (f : Nat → Row) (le : r≤j-65) (n m : Nat) :
    Stops f j n m r ↔
      (∀ k<hops j r, ∀ d : Distance, compareRay f j n m (ray j k d)=false) ∧
      (∀ d<residue j r, compareRay f j n m (ray j (hops j r) d)=false) ∧
      compareRay f j n m r=true := by
  have a := Courier.split le
  unfold Courier.edge at a
  constructor
  · intro h
    refine ⟨fun k hk d => h.1 _ ?_ ?_,fun d hd => h.1 _ ?_ ?_,h.2⟩
    all_goals unfold ray Courier.edge
    all_goals try have hd' : d.val<(residue j r).val := hd
    all_goals omega
  intro h
  refine ⟨fun z hi lo => ?_,h.2.2⟩
  have b := Courier.split lo
  unfold Courier.edge at b
  by_cases p : hops j z<hops j r
  · have w := h.1 _ p (residue j z)
    rw [ray,←Courier.split lo] at w
    exact w
  have p' : hops j z=hops j r := by omega
  have q : (residue j z).val<(residue j r).val := by omega
  have w := h.2.1 (residue j z) q
  rw [←p',ray,←Courier.split lo] at w
  exact w

theorem interrupt (a : Seal.phase 0 j=64) {i l b : Bool} (le : v≤j-65)
    (clear : Upper (v-1) (launch y n m) (Courier.seed j i l b)) (w : Nat)
    (when : w≤(2*m+2)*periodAt n+contact j v) :
    Stops (changeAt y v w) j n m v := by
  have old (z : Int) (h : v≤z) (f : z≤j-65) : compareRay (moving y) j n m z=false := by
    have pr : Program (launch y n m) j z i l b :=
      ⟨a,f,fun _ _ => clear _ (by omega)⟩
    rw [ordinary,signal pr,clear _ (by omega)]
    simp
  constructor
  · intro z h f
    have e := old z (by omega) f
    rw [compareRay,higher _ _ _ _ _ h]
    exact e
  have e := old v (by omega) le
  unfold compareRay at e ⊢
  rw [altered _ _ _ _ when]
  exact (show ∀ a b : Bool, (a ^^ b)=false → ((!a) ^^ b)=true by decide) _ _ e

theorem Device.cut (g : Device x j r n p s) (h : Device x j u (nextLevel n k) q t)
    (e : Upper (u-1) y x) (m : Nat) :
    let a := round k m
    let c := atWrite j r n p (2*a)
    let d := atWrite j r n p (2*a+1)
    First (launch y n a) j u ∧
    moving y c (r-1)=earlier y j r n p a ∧
    moving y d (r-2)=later y j r n p a ∧
    Stops (changeAt y (r-1) c) j n a (r-1) ∧
    Stops (changeAt y (r-2) d) j n a (r-2) := by
  intro a c d
  have far := g.distance h
  have e' : Upper (r-1) y x := fun _ _ => e _ (by omega)
  obtain ⟨u₁,u₂,_,test,_⟩ := g.route h e m
  have skip := (g.control e' a).2.2 u₁ u₂
  obtain ⟨i,l,b,f⟩ := g.source
  have bound := g.endAt
  have space := g.space
  have dates := g.timing false
  have ready : d≤(2*a+2)*periodAt n+contact j r := by
    unfold d atWrite
    rw [show (2*a+2)*periodAt n=(2*a+1)*periodAt n+periodAt n from Nat.succ_mul _ _]
    omega
  have sooner : c≤d := by unfold c d atWrite; rw [Nat.succ_mul (2*a) (periodAt n)];omega
  have le (z : Int) (low : z≤r) : contact j r≤contact j z := by unfold contact hops; omega
  refine ⟨test,(g.literal e' a).1.symm,(g.literal e' a).2.symm,?_,?_⟩
  · apply interrupt (i:=i) (l:=l) (b:=b) g.aligned (by omega)
    · rw [←f]; exact fun _ _ => skip _ (by omega)
    have := le (r-1) (by omega)
    omega
  apply interrupt (i:=i) (l:=l) (b:=b) g.aligned (by omega)
  · rw [←f]; exact fun _ _ => skip _ (by omega)
  have := le (r-2) (by omega)
  omega

end Rule30.Quick.Seven.Library.Rank
