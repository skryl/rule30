import Rule30.CompassBellCrestDriftWrite

/-!
One original slot can be found from an indexed bit and the length,
population and prefix population residues. An empty input supplies
one gap. Digits of an address then select a single child each.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Uniform
open Pulse (Word)
open Plan (Target Slot erase pack)
open Aligned (originPhase residue)

variable (p : Target)

def initial (w : Word) (i : Nat) : Node p :=
  w[i]?.map fun b =>
    (⟨residue p i,residue p w.length,residue p (w.count true),
      residue p ((w.take i).count true)⟩,b)

private theorem indexed (r n j q : p.Phase) (w : Word) (i : Nat) :
    (paint p r n j q (w.map some))[i]?.getD none=
      w[i]?.map (fun b => (⟨Aligned.shift p q i,r,n,
        Aligned.shift p j ((w.take i).count true)⟩,b)) := by
  induction w generalizing j q i with
  | nil => simp [paint]
  | cons b w ih =>
    cases i with
    | zero =>
      rw [List.take_zero,List.count_nil,Aligned.still p q 0 (Nat.zero_mod _),
        Aligned.still p j 0 (Nat.zero_mod _)]
      rfl
    | succ i =>
      simp only [List.map_cons,paint,List.getElem?_cons_succ,List.take_succ_cons,
        List.count_cons,Aligned.increment,ih]
      cases b <;> simp [Aligned.increment]

theorem start (w : Word) (i : Nat) :
    (tagged p (p.start w))[i]?.getD none=initial p w i := by
  simp only [tagged,Aligned.sourcePhase,Target.start,Plan.erase_pack]
  cases w with
  | nil =>
    cases i with
    | zero => rfl
    | succ i => simp [paint,initial,pack]
  | cons b w =>
    have l : max 1 (b::w).length=(b::w).length := Nat.max_eq_right (by simp)
    simp only [pack,l,Nat.sub_self,List.replicate_zero,List.append_nil]
    exact indexed p _ _ _ _ _ _

namespace Pattern
variable {p} (a : Pattern p)

def digit (z : Node p) (j : Nat) : Node p := (a.output z)[j]?.getD none

def path (w : Word) : Nat → Nat → Node p
  | 0, i => Uniform.initial p w i
  | d+1, i => a.digit (path w d (i/p.width)) (i%p.width)

theorem empty (j : Nat) : a.digit none j=none := by
  simp [digit,output,List.getElem?_replicate]
  split <;> rfl

theorem child (u : List (Node p)) (i j : Nat) (l : j<p.width) :
    (u.flatMap a.output)[p.width*i+j]?.getD none=a.digit (u[i]?.getD none) j := by
  induction u generalizing i with
  | nil => simp [empty]
  | cons z u ih =>
    rw [List.flatMap_cons]
    cases i with
    | zero =>
      rw [Nat.mul_zero,Nat.zero_add,List.getElem?_append_left (by rw [width];exact l)]
      rfl
    | succ i =>
      rw [Nat.mul_succ,List.getElem?_append_right (by rw [width];omega),width,
        show p.width*i+p.width+j-p.width=p.width*i+j by omega]
      exact ih i

theorem lookup (u : List (Node p)) (i : Nat) :
    (u.flatMap a.output)[i]?.getD none=
      a.digit (u[i/p.width]?.getD none) (i%p.width) := by
  have g := p.expands
  have e := a.child u (i/p.width) (i%p.width) (Nat.mod_lt _ (by omega))
  rw [Nat.div_add_mod] at e
  exact e

end Pattern
end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Uniform
