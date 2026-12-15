import Rule30.CompassBellCrestProjectionBase

/-!
A requested slot follows one base-W address through the transition
table. At depth d its only input dependence besides the length is
the original bit at index floor(i / W^d).
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Projection
open Pulse (Word)
open Plan (Target Slot pack)
open Aligned (residue originPhase)

variable (p : Target)

def root (q : p.Phase) (w : Word) (i : Nat) : Node p :=
  w[i]?.map (fun b => (Aligned.shift p q i,b))

def digit (r : p.Phase) (v : Node p) (j : Nat) : Node p :=
  (children p r v)[j]?.getD none

def path (w : Word) : Nat → Nat → Node p
  | 0,i => root p (originPhase p) w i
  | d+1,i => digit p (residue p w.length) (path w d (i/p.width)) (i%p.width)

theorem raw (q : p.Phase) (w : Word) (i : Nat) :
    (paint p q (w.map some))[i]?.getD none=root p q w i := by
  induction w generalizing q i with
  | nil => simp [paint,root]
  | cons b w ih =>
    cases i with
    | zero =>
      rw [root,Aligned.still p q 0 (Nat.zero_mod _)]
      rfl
    | succ i =>
      rw [root,Aligned.increment]
      exact ih _ _

theorem start (w : Word) (i : Nat) :
    (paint p (p.start w).q (p.start w).cells)[i]?.getD none=path p w 0 i := by
  cases w with
  | nil =>
    cases i with
    | zero => rfl
    | succ i => simp [Target.start,pack,paint,path,root]
  | cons b w =>
    have l : max 1 (b::w).length=(b::w).length := Nat.max_eq_right (by simp)
    simp only [Target.start,pack,l,Nat.sub_self,List.replicate_zero,List.append_nil]
    exact raw p _ _ _

theorem empty (r : p.Phase) (j : Nat) : digit p r none j=none := by
  have e (n : Nat) : paint p r (List.replicate n none)=List.replicate n none := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ,paint,ih,List.replicate_succ]
  simp only [digit,children,pack,List.map_nil,List.nil_append,e]
  by_cases l : j<p.width
  · simp [List.getElem?_replicate,l]
  simp [List.getElem?_eq_none (by simp;omega : (List.replicate p.width (none : Node p)).length≤j)]

theorem child (r : p.Phase) (u : List (Node p)) (i j : Nat) (l : j<p.width) :
    (u.flatMap (children p r))[p.width*i+j]?.getD none=
      digit p r (u[i]?.getD none) j := by
  induction u generalizing i with
  | nil => simp [empty]
  | cons a u ih =>
    rw [List.flatMap_cons]
    cases i with
    | zero =>
      rw [Nat.mul_zero,Nat.zero_add,List.getElem?_append_left (by rw [width];exact l)]
      rfl
    | succ i =>
      rw [Nat.mul_succ,List.getElem?_append_right (by rw [width];omega),width,
        show p.width*i+p.width+j-p.width=p.width*i+j by omega]
      exact ih i

theorem lookup (r : p.Phase) (u : List (Node p)) (i : Nat) :
    (u.flatMap (children p r))[i]?.getD none=
      digit p r (u[i/p.width]?.getD none) (i%p.width) := by
  have a := p.expands
  have e := child p r u (i/p.width) (i%p.width) (Nat.mod_lt _ (by omega))
  rw [Nat.div_add_mod] at e
  exact e

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Projection
