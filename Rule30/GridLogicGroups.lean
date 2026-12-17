import Rule30.GridLogicSlice

/-!
Check four assignments per proof to keep the peak memory of the
kernel reductions small. Each assignment uses all 65,536 lanes.
-/
namespace Rule30.Grid.Logic

abbrev Batch := Fin 4
def input (b i : Batch) : Input := ⟨4*b.val+i.val,by omega⟩

theorem groups (claim : Input → Prop)
    (a : ∀ i,claim (input 0 i)) (b : ∀ i,claim (input 1 i))
    (c : ∀ i,claim (input 2 i)) (d : ∀ i,claim (input 3 i)) :
    ∀ s,claim s := by
  intro s
  let v : Batch := ⟨s.val%4,by omega⟩
  have split : s=input 0 v ∨ s=input 1 v ∨ s=input 2 v ∨ s=input 3 v := by
    simp only [Fin.ext_iff,input,v]
    change s.val=4*0+s.val%4 ∨ s.val=4*1+s.val%4 ∨
      s.val=4*2+s.val%4 ∨ s.val=4*3+s.val%4
    omega
  rcases split with g|g|g|g
  · rw [g];exact a _
  · rw [g];exact b _
  · rw [g];exact c _
  rw [g];exact d _

end Rule30.Grid.Logic
