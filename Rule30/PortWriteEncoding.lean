import Rule30.PortWritePeriod

/-!
One pair of background periods serves every finite input word of an
eventually periodic program. Positions increase from left to right.
-/
namespace Rule30.PortWrite

def cycle (p : Script) (a b : Nat) (pos : 0<b) : Period :=
  ⟨List.ofFn (fun k : Fin b => tape p 0 (-↑(a+k.val : Nat))),by rw [List.length_ofFn];exact pos⟩

def box (p : Script) (a b : Nat) (pos : 0<b) : Encoding where
  left := cycle p a b pos
  right := ⟨[false],by decide⟩
  start _ := 1-(a:Int)
  data w := (List.ofFn fun i : Fin a => tape p 0 (-↑i.val)).reverse ++ w

variable {p : Script} {a b : Nat}

theorem repeats (pos : 0<b)
    (rep : ∀ j≥a,tape p 0 (-↑(j+b:Nat))=tape p 0 (-↑j))
    (j : Nat) : (cycle p a b pos).read j=tape p 0 (-↑(a+j:Nat)) := by
  simp only [cycle,Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases lt : j<b
    · rw [Nat.mod_eq_of_lt lt]
    rw [Nat.mod_eq_sub_mod (by omega),ih (j-b) (by omega),
      ←rep (a+(j-b)) (by omega),show a+(j-b)+b=a+j by omega]


theorem boxed (pos : 0<b)
    (rep : ∀ j≥a,tape p 0 (-↑(j+b:Nat))=tape p 0 (-↑j)) (w : List Bool) :
    (box p a b pos).row w = start p (blankPad w) := by
  funext j
  simp only [Encoding.row,box,List.length_append,List.length_reverse,List.length_ofFn,
    List.get_eq_getElem,start,load]
  split
  · rename_i lo
    rw [if_pos (by omega),repeats pos rep]
    congr 1
    omega
  by_cases e : j≤0
  · rw [if_pos e,dif_pos (by omega), List.getElem_append_left (by simp only [List.length_reverse,List.length_ofFn];omega),List.getElem_reverse,List.getElem_ofFn]
    simp only [List.length_ofFn]
    congr 1
    omega
  rw [if_neg e,blankPad]
  split
  · rename_i k
    rw [List.getElem_append_right (by simp only [List.length_reverse,List.length_ofFn];omega),
      List.getElem?_eq_getElem (by omega)]
    dsimp only [Option.getD]
    congr 1
    simp only [List.length_reverse,List.length_ofFn]
    omega
  rw [List.getElem?_eq_none (by omega)]
  simp [Period.read]

theorem Cyclic.fixed {i m : Nat} (h : Cyclic p i m) (pos : 0<m) :
    ∃ a b, ∃ hb : 0<b, a+b≤cap p i m ∧
      ∀ w, (box p a b hb).row w=start p (blankPad w) := by
  obtain ⟨a,b,u,v,e⟩ := h.exterior pos
  exact ⟨a,b,u,v,boxed u e⟩

end Rule30.PortWrite
