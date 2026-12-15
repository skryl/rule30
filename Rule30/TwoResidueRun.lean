import Rule30.TwoResidue

/-!
One-step conjugacy on all valid numbers, with a fixed remainder
modulus and five possible output strides. No index of the trajectory
is used to decide which arithmetic row to apply.
-/
namespace Rule30.Two.Residue
open Ray (Label Table State)
variable {m : Nat}

theorem test (p : Table m) (c : State m) :
    (compile p).done (encode c) ↔ stopped p c := by
  rw [Machine.done,encode,raw,stopped]
  cases p c.pc <;> simp [order] <;> split <;> simp

theorem action (p : Table m) (c : State m) :
    (compile p).next (encode c)=encode (step p c) := by
  obtain ⟨q,x,y⟩ := c
  rw [Machine.next,encode,raw,step]
  simp only [compile,(split q _).2]
  have tx : Prime.pack x y%6%2=0 ↔ x≠0 := by rw [← Prime.testX x y];omega
  have ty : Prime.pack x y%6%3=0 ↔ y≠0 := by rw [← Prime.testY x y];omega
  cases p q with
  | halt => rfl
  | incX a =>
    simp only [order,encode,replace,Prime.incX]
    congr 1
    omega
  | incY a =>
    simp only [order,encode,replace,Prime.incY]
    congr 1
    omega
  | decX a b =>
    cases x with
    | zero =>
      rw [order,if_neg (fun h => tx.mp h rfl)]
      simp only [replace,if_true,encode]
      congr 1
      omega
    | succ x =>
      rw [order,if_pos (tx.mpr (by omega))]
      simp only [replace,if_neg (Nat.succ_ne_zero _),encode,Nat.add_sub_cancel]
      congr 1
      rw [Prime.incX]
      omega
  | decY a b =>
    cases y with
    | zero =>
      rw [order,if_neg (fun h => ty.mp h rfl)]
      simp only [replace,if_true,encode]
      congr 1
      omega
    | succ y =>
      rw [order,if_pos (ty.mpr (by omega))]
      simp only [replace,if_neg (Nat.succ_ne_zero _),encode,Nat.add_sub_cancel]
      congr 1
      rw [Prime.incY]
      omega

theorem trajectory (p : Table m) (c : State m) (k : Nat) :
    iterateSource (compile p).next (encode c) k=encode (iterateSource (step p) c k) := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih => rw [iterateSource,action,ih,iterateSource]

theorem equivalent (p : Table m) (c : State m) :
    Halts (step p) (stopped p) c ↔
    Halts (compile p).next (compile p).done (encode c) := by
  apply exists_congr
  intro k
  rw [trajectory,test]

def lift {p : Table m} {d : Detector} (h : Simulation (compile p).next (compile p).done d) :
    Realizes p d where
  Rel c z := h.Rel (encode c) z
  finish := fun {c _} g a => h.finish g ((test p c).mpr a)
  advance := by
    intro c z g a
    obtain ⟨k,b,r,f⟩ := h.advance g (fun v => a ((test p c).mp v))
    rw [action] at r
    exact ⟨k,b,r,f⟩

end Rule30.Two.Residue
