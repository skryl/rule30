import Rule30.SwitchStream

/-!
An eventually cyclic supply always has a periodic spatial left tail.
At a cut between records the lower rays depend on the unread records
alone. All higher cells of the initial row may be arbitrary.
-/
namespace Rule30.Switch
open Diagonal.Packets
open Ground (right)

variable {r : Row} {i : Int} {x : Bool} {p q : Program} {k m : Nat}

theorem suffix (h : ∀ j, p (k+j)=q (m+j)) :
    material p k = material q m := by
  have a (n : Nat) (j : Nat) : approx p (k+j) n = approx q (m+j) n := by
    induction n generalizing j with
    | zero => rfl
    | succ n ih =>
      rw [approx,approx,h,Nat.add_assoc,Nat.add_assoc,ih]
  funext i
  simpa [material] using congrFun (a ((-i).toNat+1) 0) i

theorem restart (p : Program) (x : Bool) (k : Nat) (j : Int) (hj : j<ray k) :
    right (row p x) (16*k) j=material p k (j-ray k) := by
  have h := (orbit p x k).tape (j-ray k) (by omega)
  rwa [show ray k+(j-ray k)=j by omega,Int.zero_add] at h

theorem cyclic (p : Program) (x : Bool) (k m : Nat) (pos : 0<m)
    (h : ∀ j, k≤j → p (j+m)=p j) :
    Spatial.Repeats (row p x) (ray (k+m)-1) (2^(2*(16*(k+m)))) := by
  have u : material p (k+m)=material p k := by
    apply suffix
    intro j
    rw [show k+m+j=k+j+m by omega,h _ (by omega)]
  apply Spatial.Determined.repeats
  apply Spatial.determines (s:=16*k) (by omega : 0<24*m) (by omega)
  intro j hj
  rw [restart _ _ _ _ (by omega),u,restart _ _ _ _ (by unfold ray at *;omega)]
  congr 1
  unfold ray;omega

/-- State reached n more records after position k, initialized with y. -/
def later (p : Program) (k : Nat) (y : Bool) : Nat → Bool
  | 0 => y
  | n+1 => act (p (k+n)) (later p k y n)

theorem Ready.suffix (h : Ready r i x (material p k)) (n : Nat) :
    Ready (right r (16*n)) (i-24*n) (later p k x n) (material p (k+n)) := by
  induction n with
  | zero =>
    rw [Nat.mul_zero,show right r 0=r by funext j;simp [right,run]]
    simpa [later] using h
  | succ n ih =>
    rw [unfold_material] at ih
    have a := ih.advance
    rw [← Ground.add,show i-24*(n:Int)-24=i-24*↑(n+1:Nat) by omega] at a
    rw [later,Nat.mul_succ]
    exact a

theorem Ready.runs (h : Ready r i x (material p k)) (n : Nat) :
    Effect (right r (16*n)) (i-24*n) (p (k+n)) (later p k x n) := by
  have a := h.suffix n
  rw [unfold_material] at a
  exact a.effect

end Rule30.Switch
