import Rule30.GridDelayOrderGate

/-!
One input-independent observation path. A dyadic length scale can
be recovered directly from the candidate time. At earlier scales
the sampled ray starts in the blank eastern exterior. From the
input scale onward every rejected sample precedes the active edge.
-/
namespace Rule30.Grid.DelayWord.Order
open Ruler (frame)

def zone (k : Nat) := 1+k.log2/12
def Window (k : Nat) := firstSlot (zone k)≤k ∧ k≤lastSlot (zone k)
instance (k : Nat) : Decidable (Window k) := by unfold Window;infer_instance
def address (t : Nat) := (t-701)/37740
def path (t : Nat) : Int :=
  let k := address t
  if t=tick k+2 ∧ Window k then whereAt k else 957+↑t

theorem on_window (k : Nat) (h : Window k) :
    path (tick k+2)=whereAt k := by
  have a : address (tick k+2)=k := by unfold address tick;omega
  simp only [path,a,h,and_self,if_true]

theorem scale (n : Nat) (h : 2≤n) :
    units n≤gap n ∧ 0<gap n := by
  have a := capacity n
  have b : 2^n≤2^(12*(n-1)) := Nat.pow_le_pow_right (by decide) (by omega)
  have c := large n
  rw [gap,if_neg (by omega),units]
  omega

theorem window (n k : Nat) (l : firstSlot n≤k) (u : k≤lastSlot n) : Window k := by
  by_cases a : n≤1
  · have p : firstSlot n=6 ∧ lastSlot n=7 := by
      rcases show n=0 ∨ n=1 by omega with e|e <;> rw [e] <;> decide
    have v : k.log2<12 := (Nat.log2_lt (by omega)).mpr (by omega)
    rw [Window,show zone k=1 by unfold zone;omega,show firstSlot 1=6 by decide,
      show lastSlot 1=7 by decide]
    omega
  obtain ⟨b,c⟩ := scale n (by omega)
  have s : 1024*gap n≤k ∧ k<2048*gap n := by
    unfold lastSlot firstSlot at *
    omega
  have d : k≠0 := by omega
  have e : 12*(n-1)+10≤k.log2 ∧ k.log2<12*(n-1)+11 := by
    rw [Nat.le_log2 d,Nat.log2_lt d,Nat.pow_add,Nat.pow_add 2 (12*(n-1)) 11]
    rw [gap,if_neg a] at s
    omega
  rw [Window,show zone k=n by unfold zone;omega]
  exact ⟨l,u⟩

theorem earlier (m n : Nat) (h : 1≤m) (a : m<n) : lastSlot m<gap n := by
  by_cases b : m≤1
  · rw [show m=1 by omega,show lastSlot 1=7 by decide,gap,if_neg (by omega)]
    have t : 2^3≤2^(12*(n-1)) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have s := scale m (by omega)
  have d : 2^(12*(m-1)+12)≤2^(12*(n-1)) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.pow_add] at d
  unfold lastSlot firstSlot
  rw [gap,if_neg b,gap,if_neg (by omega)]
  rw [gap,if_neg b] at s
  omega

theorem order (n : Nat) : distance n≤firstSlot n := by
  unfold distance firstSlot
  omega

theorem early_blank (x u : Word) (k : Nat) (a : k<gap x.length) :
    run (row x u) (tick k+2) (whereAt k)=false := by
  rw [show whereAt k=Drift.ray k-4+↑(tick k+2) by unfold whereAt Drift.ray tick;omega,
    ←frame]
  exact dry x u _ _ (by unfold Drift.ray;omega)

theorem quiet (x u : Word) (h : x.length=u.length) (e : pack u<number x) (t : Nat) :
    run (row x u) t (path t)=false := by
  let k := address t
  have z : path t=if t=tick k+2 ∧ Window k then whereAt k else 957+↑t := rfl
  rw [z]
  split
  · next a =>
    have b := a.2
    unfold Window at b
    rw [a.1]
    by_cases f : zone k<x.length
    · have v := earlier (zone k) x.length (by unfold zone;omega) f
      exact early_blank x u k (by omega)
    have l : firstSlot x.length≤k := by
      by_cases p : zone k=x.length
      · rw [p] at b;exact b.1
      by_cases y : x.length=0
      · rw [y,show firstSlot 0=6 by decide]
        unfold firstSlot units at b
        omega
      have w := earlier x.length (zone k) (by omega) (by omega)
      unfold lastSlot firstSlot at *
      omega
    have d := order x.length
    rw [←Bool.not_eq_true,crossing x u h k (by omega) (by omega)]
    omega
  exact dry x u t 957 (by omega)

theorem report (x u : Word) (h : x.length=u.length) (e : number x≤pack u) :
    let k := firstSlot x.length+pack u-number x
    run (row x u) (tick k+2) (path (tick k+2))=true := by
  let k := firstSlot x.length+pack u-number x
  have a : pack u≤units x.length := by
    rw [h]
    exact Nat.le_trans (bounded u) (Nat.le_max_right _ _)
  have l : firstSlot x.length≤k := by unfold k;omega
  have r : k≤lastSlot x.length := by unfold k lastSlot;omega
  have d := order x.length
  change run _ (tick k+2) (path (tick k+2))=true
  rw [on_window k (window x.length k l r),crossing x u h k (by omega) (by unfold k;omega)]
  unfold k
  omega

/-- A single path and an unbounded run on every input. -/
theorem detects (x u : Word) (h : x.length=u.length) :
    (∃ t, run (row x u) t (path t)=true) ↔ number x≤pack u := by
  constructor
  · rintro ⟨t,q⟩
    apply Nat.le_of_not_gt
    intro e
    rw [quiet x u h (by omega) t] at q
    contradiction
  intro e
  exact ⟨_,report x u h e⟩

end Rule30.Grid.DelayWord.Order
