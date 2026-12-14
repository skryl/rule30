import Rule30.SwitchStep

/-!
A single ordinary orbit executes any finite or infinite stream of
records. Each finite segment of the initial tape requires only a
finite segment of the record stream. No controller values are used
when the tape is made.
-/
namespace Rule30.Switch
open Diagonal.Packets
open Ground (right)

abbrev Program := Nat → Card

def Prefix (n : Nat) (r q : Row) := ∀ i : Int, -↑n≤i → r i=q i

variable {n m : Nat} {r q : Row}

theorem Prefix.growth (h : Prefix n r q) (w t u l : Nat) (le : l≤n) :
    grow r w t u l=grow q w t u l := by
  induction l with
  | zero => rfl
  | succ l ih => rw [grow,grow,ih (by omega),h _ (by omega)]

theorem Prefix.extend (h : Prefix n r q) (w t u : Nat) :
    Prefix (w+n) (build r w t u) (build q w t u) := by
  intro i hi
  rw [by_depth _ _ _ _ n _ (by omega),by_depth _ _ _ _ n _ (by omega),
      h.growth _ _ _ _ (by omega)]

theorem Prefix.stitched (h : Prefix n r q) (p : Card) :
    Prefix (24+n) (stitch p r) (stitch p q) := by
  rw [show 24+n=18+(6+n) by omega]
  exact (h.extend _ _ _).extend _ _ _

def approx (p : Program) (k : Nat) : Nat → Row
  | 0 => fun _ => false
  | n+1 => stitch (p k) (approx p (k+1) n)

def material (p : Program) (k : Nat) : Row :=
  fun i => approx p k ((-i).toNat+1) i

theorem approx_top (p : Program) (k n : Nat) (i : Int) (hi : 0≤i) :
    approx p k n i=false := by
  cases n with
  | zero => rfl
  | succ n => exact build_blank _ _ _ _ _ hi

theorem converge (p : Program) (k n m : Nat) (le : n≤m) :
    Prefix (24*n) (approx p k n) (approx p k m) := by
  induction n generalizing k m with
  | zero =>
    intro i hi
    rw [approx_top _ _ _ _ (by omega),approx_top _ _ _ _ (by omega)]
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [approx,approx,Nat.mul_succ,Nat.add_comm]
      exact (ih _ _ (by omega)).stitched _

theorem finite (p : Program) (k n : Nat) :
    Prefix (24*n) (approx p k n) (material p k) := by
  intro i hi
  have h := converge p k n (n+(-i).toNat+1) (by omega) i hi
  exact h.trans (converge p k ((-i).toNat+1) (n+(-i).toNat+1) (by omega) i (by omega)).symm

theorem unfold_material (p : Program) (k : Nat) :
    material p k=stitch (p k) (material p (k+1)) := by
  funext i
  exact ((finite p (k+1) (-i).toNat).stitched (p k)) i (by omega)

def row (p : Program) (x : Bool) := Forward.put (material p 0) 0 x

def eval (p : Program) (x : Bool) : Nat → Bool
  | 0 => x
  | k+1 => act (p k) (eval p x k)

def ray (k : Nat) : Int := -24*↑k

theorem blank (p : Program) (x : Bool) (i : Int) (hi : 0<i) : row p x i=false := by
  rw [row,Forward.put,if_neg (by omega),unfold_material]
  exact build_blank _ _ _ _ _ (by omega)

theorem initial (p : Program) (x : Bool) : Ready (row p x) 0 x (material p 0) := by
  refine ⟨by simp [row,Forward.put],?_⟩
  intro i hi
  rw [row,Forward.put,if_neg (by omega)]

theorem orbit (p : Program) (x : Bool) (k : Nat) :
    Ready (right (row p x) (16*k)) (ray k) (eval p x k) (material p k) := by
  induction k with
  | zero =>
    have h := initial p x
    rw [Nat.mul_zero,show right (row p x) 0=row p x by funext i;simp [right,run]]
    simpa [ray,eval] using h
  | succ k ih =>
    rw [unfold_material] at ih
    have h := ih.advance
    rw [← Ground.add,show ray k-24=ray (k+1) by unfold ray;omega] at h
    rw [eval,Nat.mul_succ]
    exact h

theorem execute (p : Program) (x : Bool) (k : Nat) :
    Effect (right (row p x) (16*k)) (ray k) (p k) (eval p x k) := by
  have h := orbit p x k
  rw [unfold_material] at h
  exact h.effect

end Rule30.Switch
