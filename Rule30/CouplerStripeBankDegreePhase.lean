import Rule30.CouplerStripeBankDegreeWords

/-! At settled dates congruent modulo four, identical lower tap bits on the same orbit force the entire preceding half-line to agree. This applies to every higher rank of a single finite preparation. -/
namespace Rule30.WriteChain.Bank.Degree
open Carrier (Agree ray)
open Strip.Head.Train.Compare.Order.Bridge.Bank
open Strip.Head.Train.Compare.Order.Bridge.Bank.Relay (slot record)
open Plan.Packed (ones ones_bit)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

def observe (x : Row) (s i : Nat) := ray x s (rank x i)

variable {x : Row} {s n u : Nat}

theorem countTicks (h : splitAtOne x) {a b k : Nat} (l : a≤b) (c : a%4=b%4) (ha : ready x k≤a)
    (e : ∀i : Nat,i<k → observe x a i=observe x b i) :
    ∃m : Nat,b=a+span k*m := by
  induction k with
  | zero =>
    refine ⟨b/4-a/4,?_⟩
    rw [show span 0=4 by rfl]
    omega
  | succ k ih =>
    have f := Nat.le_trans (settled h (Nat.le_succ k)) ha
    obtain ⟨q,g⟩ := ih f (fun i b => e _ (by omega))
    obtain ⟨m,d⟩ : ∃m : Nat,q=m+m ∨ q=m+m+1 := ⟨q/2,by omega⟩
    rcases d with d|d
    · exact ⟨m,by rw [g,d,double,Nat.mul_add,Nat.add_mul]⟩
    have u := e k (by omega)
    rw [observe,observe,g,d,Nat.mul_add,Nat.mul_one,Nat.mul_add,←Nat.add_mul,←Nat.add_assoc,
      show a+(span k+span k)*m+span k=a+span k+(span k+span k)*m by omega] at u
    have z := (((clock h k).cycle.later
      (Nat.le_trans f (Nat.le_add_right a (span k)))).times m) _ (Int.le_refl _)
    change ray x (a+span k+(span k+span k)*m) (rank x k)=ray x (a+span k) (rank x k) at z
    rw [z] at u
    exact False.elim ((show ∀r : Bool,r≠(!r) by decide) _ (u.trans ((clock h k).flip _ f)))

theorem identical (h : splitAtOne x) {a b k : Nat} (c : a%4=b%4) (ha : ready x k≤a)
    (hb : ready x k≤b) (e : ∀i : Nat,i<k → observe x a i=observe x b i) :
    Agree (↑(rank x k)-1) (ray x a) (ray x b) := by
  rcases Nat.le_total a b with l|l
  · obtain ⟨m,g⟩ := countTicks h l c ha e
    rw [g]
    exact fun i v => ((((clock h k).prior.later ha).times m) _ v).symm
  obtain ⟨m,g⟩ := countTicks h l c.symm hb (fun i v => (e i v).symm)
  rw [g]
  exact ((clock h k).prior.later hb).times m


def actual (x : Row) (s n : Nat) (w : Word) :=
  control x n (atWord x s n w)

theorem reads (x : Row) (s n : Nat) : uses n (actual x s n) := by
  intro w z e
  rw [actual,actual,atWord,atWord,dependsOn x s w z n e]

theorem driven (h : splitAtOne x) (l : ready x n≤s) (r : ready x n≤u)
    (c : s%4=u%4) :
    control x n u=actual x s n (observe x u) := by
  have p := set h s (observe x u) n l
  have a : ready x n≤atWord x s n (observe x u) := Nat.le_trans l (Nat.le_add_right _ _)
  exact identical h (by unfold atWord;omega) r a (fun i b => (p i b).symm) _ (by omega)

end Rule30.WriteChain.Bank.Degree
