import Rule30.CompassClassEasy

/-!
In the exceptional case, each macro-cell has a nonzero
deleting increment. It can set the phase arbitrarily, produce
one desired symbol and reset the phase to its previous value.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Class

open Triad

structure Recipe (T : Table) where
  a : P
  b : P
  k : Nat
  r : P
  live : Active a b
  empty : T.rule a=[]
  advance : T.move a≠0
  output : T.rule b=List.replicate k r
  residue : k%3≠0
  aligned : k=1 ∨ T.move b=0

def hops (d z : P) := if z=0 then 0 else if z=d then 1 else 2

theorem adjust (d p q s : P) (h : d≠0) :
    p+s+Trim.advance d (hops d (q-p))=q+s := by decide +revert +kernel

theorem addShift (c r s : P) : c-r+s+r=s+c := by decide +revert
theorem slide (c d s : P) : c+s+d=c+d+s := by decide +revert
theorem markShift (b : P) : 2-b+b=2 := by decide +revert
theorem target (a d r : P) : a-d-r+d+r=a := by decide +revert

namespace Recipe
variable {T : Table} (R : Recipe T) {M : Nat}

def ActiveAt (M : Nat) := M%3≠0 ∧ (M=1 ∨ T.move R.b=0)
def scale (M : Nat) := shrink T R.b R.r M
def shift := 2-R.b
def base := R.a-R.shift-R.r

theorem start : R.ActiveAt 1 := ⟨by decide,.inl rfl⟩

theorem positive (h : R.ActiveAt M) : 0<M := by
  have := h.1;omega

theorem later (h : R.ActiveAt M) : R.ActiveAt (M*R.k) := by
  refine ⟨?_,?_⟩
  · rw [Nat.mul_mod]
    have f := h.1
    have g := R.residue
    rcases (show M%3=1 ∨ M%3=2 by omega) with a|a <;>
      rcases (show R.k%3=1 ∨ R.k%3=2 by omega) with b|b <;>
      rw [a,b] <;> decide
  rcases h.2 with f|f
  · rw [f,Nat.one_mul];exact R.aligned
  exact .inr f

theorem stride (h : R.ActiveAt M) : (R.scale M).move R.a≠0 :=
  reaches _ R.advance h.1

theorem erase (M : Nat) : (R.scale M).rule R.a=[] := by
  simp [scale,shrink,R.live.2.2]

theorem outputAt (M : Nat) (p : P) : child (R.scale M) p R.b=[p+R.r] := by
  simp [child,scale,shrink]

def gap (M : Nat) (p q : P) :=
  List.replicate (hops ((R.scale M).move R.a) (q-p)) R.a

theorem blank (M : Nat) (p q : P) : Clear (R.gap M p q) := by
  intro m
  exact R.live.1 (List.mem_replicate.mp m).2.symm

theorem reach (h : R.ActiveAt M) (p q s : P) :
    Triad.finish (R.scale M) (p+s) (R.gap M p q)=q+s := by
  rw [gap,sameEnd]
  exact adjust _ _ _ _ (R.stride h)

theorem lost (M : Nat) (p q s : P) : out (R.scale M) s (R.gap M p q)=[] :=
  vanish (R.erase M) (fun _ m => (List.mem_replicate.mp m).2) _

def code (M : Nat) (c : P) :=
  R.gap M R.base (c-R.r) ++
    R.b::R.gap M (c-R.r+(R.scale M).move R.b) R.base

theorem safeCode (M : Nat) (c : P) : Clear (R.code M c) :=
  joined.mpr ⟨R.blank _ _ _,one.mpr ⟨R.live.2.1,R.blank _ _ _⟩⟩

theorem contains (M : Nat) (c : P) : R.b∈R.code M c :=
  List.mem_append_right _ List.mem_cons_self

theorem emits (h : R.ActiveAt M) (s c : P) :
    Triad.finish (R.scale M) (R.base+s) (R.code M c)=R.base+s ∧
    out (R.scale M) (R.base+s) (R.code M c)=[s+c] := by
  rw [code,finishJoin,outJoin,R.reach h,R.lost,Triad.finish,out,R.outputAt,R.lost,
    slide _ ((R.scale M).move R.b),R.reach h,addShift]
  exact ⟨rfl,rfl⟩

end Recipe

end Rule30.Rotor.Front.Pair.Compass.Class
