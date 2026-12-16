import Rule30.ForwardLoomPlaitContact

/-! These cells represent the ones actually produced when the
literal Bobbin binary tape completes its first sweep. The whole
first reduction is present on equal inputs. On unequal positive
inputs the unequal generated pair itself is present before veto. -/
namespace Rule30.ForwardLoom.Plait
open Bobbin.Fifo (Tape State read stamp)
open Bobbin.Fifo.Depth (tree)

def born (i j : Nat) := read (tape i j) (stamp (tape i j) 1)
def sequence (f : Nat → Bool) (n : Nat) : Tape := List.ofFn fun k : Fin n => value (f k.val)

variable {x : Row} {i j k n : Nat}

theorem length (i : Nat) : (Bobbin.Fifo.Depth.digits (tree i)).length=span (i+1) := by
  rw [size,labels,Bobbin.Fifo.Depth.digits,List.length_map]

theorem index (l : k<span (i+1)) :
    (Bobbin.Fifo.Depth.digits (tree i))[k]?=some (value (label (i+1) k)) := by
  rw [size,labels] at l
  rw [Bobbin.Fifo.Depth.digits,List.getElem?_map,List.getElem?_eq_getElem l,label,labels,
    List.getElem?_eq_getElem l]
  rfl

theorem Loaded.writes (g : Loaded x (i+1) (j+1) n)
    (l : k<n) (u : k<span (i+1)) (h : intact (i+1) (j+1) k=true) :
    let s := born (i+1) (j+1)
    s.ones[k]?=some (value (Plait.leftBit x k)) ∧
    s.ones[span (i+1)+k]?=some (value (rightBit x k)) := by
  have b := right _ _ _ h u
  have e := (g.pivots l h).2.2.1
  have q : (born (i+1) (j+1)).ones=Bobbin.Fifo.Depth.digits (tree i)++Bobbin.Fifo.Depth.digits (tree j) := by
    rw [born,generated];rfl
  dsimp only
  rw [q,List.getElem?_append_left (by rw [length];exact u),index u,
    List.getElem?_append_right (by rw [length];omega),length,Nat.add_sub_cancel_left,index b,
    g.leftBit l h,e]
  exact ⟨rfl,rfl⟩

theorem Loaded.consumed (g : Loaded x (i+1) (j+1) n)
    (l : k<n) (u : k<span (i+1)) (h : intact (i+1) (j+1) k=true) :
    let s := born (i+1) (j+1)
    let r := sample x k 9
    s.ones[k]?=some (value (r 7)) ∧ s.ones[span (i+1)+k]?=some (value (r 4)) ∧
      (intact (i+1) (j+1) (k+1)=true ↔ r 7=r 4) := by
  have p := g.pivots l h
  obtain ⟨a,b⟩ := g.writes l u h
  dsimp only
  rw [p.2.2.2]
  refine ⟨a,b,?_⟩
  change (_ ↔ Plait.leftBit x k=rightBit x k)
  rw [intact,h,Bool.true_and,beq_iff_eq,g.leftBit l h,p.2.2.1]

theorem allWrites {f : Nat → Bool}
    (h : ∀k,k<span (i+1) → f k=label (i+1) k) :
    sequence f (span (i+1))=Bobbin.Fifo.Depth.digits (tree i) := by
  apply List.ext_getElem (by rw [sequence,List.length_ofFn,length])
  intro k l r
  simp only [sequence,List.getElem_ofFn,Bobbin.Fifo.Depth.digits,List.getElem_map]
  rw [h k (by rw [←length];exact r)]
  have q : k<(tree i).length := by rw [Bobbin.Fifo.Depth.digits,List.length_map] at r;exact r
  rw [label,labels,List.getElem?_eq_getElem q]
  rfl

theorem Loaded.reduction (g : Loaded x (i+1) (i+1) n) (l : span (i+1)≤n) :
    born (i+1) (i+1)=State.mk 0
      (sequence (Plait.leftBit x) (span (i+1))++sequence (rightBit x) (span (i+1))) := by
  have u (k : Nat) : intact (i+1) (i+1) k=true := (close _ _ _).mpr fun _ _ => rfl
  rw [born,generated,allWrites (f:=Plait.leftBit x) (fun k q => g.leftBit (by omega) (u k)),
      allWrites (f:=rightBit x) (fun k q => (g.pivots (by omega) (u k)).2.2.1)]
  rfl

theorem Loaded.conflict (g : Loaded x (i+1) (j+1) n)
    (l : min (span (i+1)) (span (j+1))≤n) (u : i≠j) :
    ∃k,k<n ∧ k<span (i+1) ∧ k<span (j+1) ∧ intact (i+1) (j+1) k=true ∧
      sample x k 9 7≠sample x k 9 4 := by
  apply Classical.byContradiction
  intro z
  have h (k : Nat) (a : k≤n) : intact (i+1) (j+1) k=true := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have q := ih (by omega)
      have b := enough q (by omega)
      apply (g.consumed (by omega) b.1 q).2.2.mpr
      exact Decidable.byContradiction fun e => z ⟨k,by omega,b.1,b.2,q,e⟩
  exact u (Nat.succ.inj ((compare l).mp (h _ (Nat.le_refl _))))

end Rule30.ForwardLoom.Plait
