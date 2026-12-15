import Rule30.CompassBellCrestUniformBase

/-!
A finite phase potential for unmarked writes of different lengths
and different populations. For a write at starting phase r, the
change in potential must equal the sum of the prospective write
lengths of its children, modulo the phase count. The marked weight
is free because the first marked command is the endpoint.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Potential
open Plan (Target)
open Pulse (Word)
open Aligned (colours roots after)

abbrev Edge (p : Target) := p.Phase × p.Phase

def charge {p : Target} (weight : p.Phase → Nat) (u : List p.Phase) :=
  (u.map weight).sum

structure Law (p : Target) where
  weight : p.Phase → Nat
  φ : p.Phase → p.Phase
  lengths : ∀ q,q≠p.mark → (p.prog.rules q).length%p.prog.size=weight q%p.prog.size
  balance : ∀ q,q≠p.mark → ∀ r,
    Aligned.shift p (φ r) (charge weight (colours p r (p.prog.rules q)))=
      φ (Aligned.shift p r (weight q))

variable {p : Target}

theorem add (q : p.Phase) (u v : Nat) :
    Aligned.shift p q (u+v)=Aligned.shift p (Aligned.shift p q u) v := by
  apply Fin.ext
  simp only [Aligned.shift,Nat.mod_add_mod,Nat.add_assoc]

theorem same (q : p.Phase) {u v : Nat} (h : u%p.prog.size=v%p.prog.size) :
    Aligned.shift p q u=Aligned.shift p q v := by
  apply Fin.ext
  simp only [Aligned.shift]
  rw [Nat.add_mod,h,←Nat.add_mod]

theorem move (q r : p.Phase) (n : Nat) :
    Aligned.shift p (Aligned.shift p q r.val) n=Aligned.shift p q (Aligned.shift p r n).val := by
  rw [←add]
  apply same
  simp only [Aligned.shift,Nat.mod_mod]

def minus (q r : p.Phase) := Aligned.shift p q (p.prog.size-r.val)

theorem restore (q r : p.Phase) : Aligned.shift p (minus q r) r.val=q := by
  rw [minus,←add,Nat.sub_add_cancel (Nat.le_of_lt r.isLt)]
  exact Aligned.still _ _ _ (Nat.mod_self _)

namespace Law
variable (a : Law p)

def paint : p.Phase → List p.Phase → List (Edge p)
  | _,[] => []
  | r,q::u => (q,r)::paint (Aligned.shift p r (a.weight q)) u

def children (e : p.Phase) (z : Edge p) :=
  a.paint (Aligned.shift p e (a.φ z.2).val) (colours p z.2 (p.prog.rules z.1))

def nodes (s : p.Frame) := a.paint (after p s) (roots p s)

def Ready (e : p.Phase) (s : p.Frame) :=
  Aligned.shift p e (a.φ (after p s)).val=
    Aligned.shift p (after p s) (charge a.weight (roots p s))

theorem paintLength (r : p.Phase) (u : List p.Phase) : (a.paint r u).length=u.length := by
  induction u generalizing r with
  | nil => rfl
  | cons q u ih => rw [paint,List.length_cons,ih,List.length_cons]

theorem paintAppend (r : p.Phase) (u v : List p.Phase) :
    a.paint r (u++v)=a.paint r u++a.paint (Aligned.shift p r (charge a.weight u)) v := by
  induction u generalizing r with
  | nil =>
    rw [show charge a.weight []=0 from rfl,Aligned.still p _ 0 (Nat.zero_mod _)]
    rfl
  | cons q u ih =>
    rw [List.cons_append,paint,paint,ih,
      show charge a.weight (q::u)=a.weight q+charge a.weight u from rfl,add]
    rfl

theorem phases (r : p.Phase) (u : List p.Phase) : (a.paint r u).map Prod.fst=u := by
  induction u generalizing r with
  | nil => rfl
  | cons q u ih => rw [paint,List.map_cons,ih]

theorem report (s : p.Frame) : p.reports s ↔ ∃ z∈a.nodes s,z.1=p.mark := by
  rw [Aligned.reports,←a.phases (after p s) (roots p s),List.mem_map]
  rfl

end Law
end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Potential
