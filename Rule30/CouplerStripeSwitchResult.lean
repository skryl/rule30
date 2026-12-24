import Rule30.CouplerStripeSwitchSignal

/-! Two independent sparse addresses form a comparison. A fixed
nine-cell word appears at one fixed station and the bit two sites
to its west reports the comparison at that very first appearance. -/
namespace Rule30.WriteChain.Switch
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)

variable {a b : Lane}

theorem idle (e : ¬∃n,Occupied a b n) : entries a b=background := by
  funext j
  apply vacant
  intro l
  have z : ∀n,a n=false ∧ b n=false := by
    intro n
    cases w : a n <;> cases v : b n
    · exact ⟨rfl,rfl⟩
    · exact False.elim (e ⟨n,Or.inr v⟩)
    · exact False.elim (e ⟨n,Or.inl w⟩)
    exact False.elim (e ⟨n,Or.inl w⟩)
  exact z _

theorem earliestPair {n : Nat} (h : Occupied a b n) :
    ∃i,Empty a b i ∧ Occupied a b i := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases w : ∃i,i<n ∧ Occupied a b i
    · obtain ⟨i,v,e⟩ := w
      exact ih i v e
    refine ⟨n,?_,h⟩
    intro i l
    cases p : a i <;> cases q : b i
    · exact ⟨rfl,rfl⟩
    · exact False.elim (w ⟨i,l,Or.inr q⟩)
    · exact False.elim (w ⟨i,l,Or.inl p⟩)
    exact False.elim (w ⟨i,l,Or.inl p⟩)

theorem detects (a b : Lane) :
    (∃t,event (entries a b) t) ↔ ∃n,Occupied a b n := by
  constructor
  · rintro ⟨t,f⟩
    apply Classical.byContradiction
    intro e
    rw [idle e] at f
    exact everywhere _ _ f
  rintro ⟨n,h⟩
  obtain ⟨i,l,o⟩ := earliestPair h
  exact ⟨_,(detect l o).1⟩

theorem anywhere (a b : Lane) :
    (∃j t,Word (entries a b) t j) ↔ ∃n,Occupied a b n := by
  constructor
  · rintro ⟨j,t,f⟩
    apply Classical.byContradiction
    intro e
    rw [idle e] at f
    exact everywhere _ _ f
  intro h
  obtain ⟨t,e⟩ := (detects a b).mpr h
  exact ⟨_,t,e⟩

def pin (k i : Nat) := decide (k=i)
def compare (k l : Nat) := entries (pin k) (pin l)
def arrivalTime (k l : Nat) := 980*min k l+if k≤l then 1953 else 2081

theorem sparse (k l : Nat) (j : Int) (x : j≠offset k) (y : j≠offset l+15) :
    compare k l j=background j := by
  unfold compare entries pin
  unfold offset at x y
  split
  · rfl
  split
  · rw [decide_eq_false (by omega),sameBase j 0 (by omega)]
    decide
  split
  · rw [decide_eq_false (by omega),sameBase j 15 (by omega)]
    decide
  rfl

theorem inputs (k l : Nat) :
    compare k l (offset k)=false ∧ compare k l (offset l+15)=true := by
  rw [compare,(literal _ _ k).1,(literal _ _ l).2]
  simp [pin]

theorem compareAt (k l : Nat) :
    Signalled (compare k l) (arrivalTime k l) (decide (k≤l)) ∧
      Rule30.run (compare k l) (arrivalTime k l+1) (-1902)=decide (k≤l) := by
  have u : Empty (pin k) (pin l) (min k l) := by
    intro i h
    exact ⟨decide_eq_false (by omega),decide_eq_false (by omega)⟩
  have v : Occupied (pin k) (pin l) (min k l) := by
    rcases Nat.le_total k l with z|z
    · exact Or.inl (decide_eq_true (by omega))
    exact Or.inr (decide_eq_true (by omega))
  have e : pin k (min k l)=decide (k≤l) := by
    unfold pin
    by_cases p : k≤l <;> simp [p] <;> omega
  have g := And.intro (detect u v) (writes u v)
  rw [arrival,e] at g
  have w : launchAt (min k l)+index (decide (k≤l))=arrivalTime k l := by
    unfold launchAt index arrivalTime
    split <;> split <;> simp_all <;> omega
  rw [w] at g
  exact g

theorem oneStation (k l : Nat) :
    event (compare k l) (arrivalTime k l) ∧
    (∀u,u<arrivalTime k l → ¬event (compare k l) u) ∧
    (Rule30.run (compare k l) (arrivalTime k l) (-1912)=false ↔ k≤l) ∧
    Rule30.run (compare k l) (arrivalTime k l+1) (-1902)=decide (k≤l) := by
  obtain ⟨⟨a,b,c⟩,d⟩ := compareAt k l
  exact ⟨a,b,by rw [c];simp,d⟩

end Rule30.WriteChain.Switch
