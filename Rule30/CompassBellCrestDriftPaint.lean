import Rule30.CompassBellCrestUniform

/-!
Attach the four residues to every occupied slot, including zeros.
A gap still carries no label. Painting distributes over adjacent
blocks with two offsets, the number of nongaps and the number
of ones in the first block.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Uniform
open Plan (Target Slot erase pack)
open Pulse (Word)
open Aligned (after originPhase residue)

variable (p : Target)

abbrev Node := Option (Key p × Bool)

def paint (r n : p.Phase) : p.Phase → p.Phase → List Slot → List (Node p)
  | _,_,[] => []
  | j,q,none::u => none :: paint r n j q u
  | j,q,some b::u =>
    some (⟨q,r,n,j⟩,b) :: paint r n (if b then p.inc j else j) (p.inc q) u

def strip (z : Node p) : Slot := z.map Prod.snd

def tagged (s : p.Frame) :=
  paint p (after p s) (residue p ((erase s.cells).count true)) (originPhase p) s.q s.cells

theorem erased (r n j q : p.Phase) (u : List Slot) :
    (paint p r n j q u).map (strip p)=u := by
  induction u generalizing j q with
  | nil => rfl
  | cons b u ih => cases b <;> rw [paint,List.map_cons,ih] <;> rfl

theorem paintLen (r n j q : p.Phase) (u : List Slot) :
    (paint p r n j q u).length=u.length := by
  rw [←List.length_map (f:=strip p),erased]

theorem paintAppend (r n j q : p.Phase) (u v : List Slot) :
    paint p r n j q (u++v)=paint p r n j q u ++
      paint p r n (Aligned.shift p j ((erase u).count true))
        (Aligned.shift p q (erase u).length) v := by
  induction u generalizing j q with
  | nil =>
    simp only [List.nil_append,paint,show erase []=[] from rfl,
      List.length_nil,List.count_nil,Aligned.still p j 0 (Nat.zero_mod _),
      Aligned.still p q 0 (Nat.zero_mod _)]
  | cons b u ih =>
    cases b with
    | none => rw [List.cons_append,paint,paint,ih];rfl
    | some b =>
      rw [List.cons_append,paint,paint,ih]
      have e : erase (some b::u)=b::erase u := rfl
      rw [e,List.length_cons,Aligned.increment,List.count_cons]
      cases b <;> simp only [Bool.false_eq_true,if_false,if_true,beq_iff_eq,
        Nat.add_zero,List.cons_append,Aligned.increment]

theorem gaps (r n j q : p.Phase) (m : Nat) :
    paint p r n j q (List.replicate m none)=List.replicate m none := by
  induction m with
  | zero => rfl
  | succ m ih => rw [List.replicate_succ,paint,ih,List.replicate_succ]

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Uniform
