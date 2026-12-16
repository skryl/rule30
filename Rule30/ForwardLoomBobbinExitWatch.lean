import Rule30.ForwardLoomBobbinExitRun

/-! The clock of every generated reading is independent of the first
input bit. All the ordinary readings have phase two. Only the last
reading is taken at phase three. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Gear.Counter.Exit
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

theorem bits (i : Index) (c : Ring.Pair) {x w : Word} {t : Nat}
    (h : line source x t=cell i false c++w) :
    field x (t+low i)=some (data i c).2 ∧ field x (t+high i)=some (data i c).1 := by
  have u := (point (checked i c).1 [] []).1
  have v := (point (checked i c).2.1 [] []).1
  have e : page i [c]=cell i false c++trailer i := by simp [page,body]
  have f : work []=0 := rfl
  have z := dates i
  have L : low i<(cell i false c).length := by rw [cellLength];change low i<12765;omega
  have H : high i<(cell i false c).length := by rw [cellLength];change high i<12765;omega
  rw [f,Nat.zero_add,List.nil_append,e,List.getElem?_append_left L] at u
  rw [f,Nat.zero_add,List.nil_append,e,List.getElem?_append_left H] at v
  rw [peek h _ (by rw [List.length_append];omega),peek h _ (by rw [List.length_append];omega),
    List.getElem?_append_left L,List.getElem?_append_left H]
  exact ⟨u,v⟩

theorem count (n : Nat) (u : Tape) (a : Bool) (m : Nat) (h : m+1<rounds n) :
    let t := date n u (m+1)
    let i := Ring.stage m
    let c := value (a,true) m
    let w := word n u a
    field w (t+low i)=some c.2 ∧ field w (t+high i)=some c.1 ∧
      phase (t+low i)=2 ∧ phase (t+high i)=2 := by
  obtain ⟨_,p,e⟩ := runs n u a (m+1) (Nat.le_of_lt h)
  rw [entry,if_neg (by omega)] at p
  have z := bits (Ring.stage m) (a,true) e
  rw [state] at z
  have q : ∀x y,phase (x+y)=phase x+phase y := fun _ _ => Fin.ext (Nat.add_mod _ _ _)
  dsimp only
  refine ⟨z.1,z.2,?_⟩
  rw [q,q,p]
  exact (dates (Ring.stage m)).2.2.2

theorem decision (n : Nat) (u : Tape) (a : Bool) :
    let t := date n u (rounds n)
    let w := word n u a
    field w (t+277)=some false ∧ field w (t+8377)=some a ∧ phase (t+8377)=3 := by
  obtain ⟨_,p,e⟩ := fourth n u a
  have z := bits 0 (a,true) e
  rw [show data 0 (a,true)=(a,false) by cases a <;> rfl] at z
  dsimp only
  refine ⟨z.1,z.2,?_⟩
  rw [show ∀x y,phase (x+y)=phase x+phase y from fun _ _ => Fin.ext (Nat.add_mod _ _ _),p]
  rfl

end Rule30.ForwardLoom.Bobbin.Fifo.Gear.Counter.Exit
