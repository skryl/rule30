import Rule30.TrackQuorumDFAPack

/-! Each of the twenty unlabeled descending trees uses only a suffix of
the 172-bit record. Keep the decisions separate to bound kernel memory. -/
namespace Rule30.TrackQuorum.DFA.Five
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

def representatives : List V := [
  ⟨0,0,0,0,0⟩,
  ⟨0,0,0,0,1⟩,
  ⟨0,0,0,1,1⟩,
  ⟨0,0,0,1,2⟩,
  ⟨0,0,0,1,4⟩,
  ⟨0,0,1,1,1⟩,
  ⟨0,0,1,1,2⟩,
  ⟨0,0,1,1,3⟩,
  ⟨0,0,1,2,3⟩,
  ⟨0,0,1,3,3⟩,
  ⟨0,0,1,3,4⟩,
  ⟨0,1,1,1,1⟩,
  ⟨0,1,1,1,2⟩,
  ⟨0,1,1,2,2⟩,
  ⟨0,1,1,2,3⟩,
  ⟨0,1,1,2,4⟩,
  ⟨0,1,2,2,2⟩,
  ⟨0,1,2,2,3⟩,
  ⟨0,1,2,3,3⟩,
  ⟨0,1,2,3,4⟩]

private theorem tree0 : check ⟨0,0,0,0,0⟩ 7=0 := by decide +kernel
private theorem tree1 : check ⟨0,0,0,0,1⟩ 19=0 := by decide +kernel
private theorem tree2 : check ⟨0,0,0,1,1⟩ 24=0 := by decide +kernel
private theorem tree3 : check ⟨0,0,0,1,2⟩ 25=0 := by decide +kernel
private theorem tree4 : check ⟨0,0,0,1,4⟩ 36=0 := by decide +kernel
private theorem tree5 : check ⟨0,0,1,1,1⟩ 24=0 := by decide +kernel
private theorem tree6 : check ⟨0,0,1,1,2⟩ 32=0 := by decide +kernel
private theorem tree7 : check ⟨0,0,1,1,3⟩ 50=0 := by decide +kernel
private theorem tree8 : check ⟨0,0,1,2,3⟩ 54=0 := by decide +kernel
private theorem tree9 : check ⟨0,0,1,3,3⟩ 59=0 := by decide +kernel
private theorem tree10 : check ⟨0,0,1,3,4⟩ 99=0 := by decide +kernel
private theorem tree11 : check ⟨0,1,1,1,1⟩ 24=0 := by decide +kernel
private theorem tree12 : check ⟨0,1,1,1,2⟩ 54=0 := by decide +kernel
private theorem tree13 : check ⟨0,1,1,2,2⟩ 61=0 := by decide +kernel
private theorem tree14 : check ⟨0,1,1,2,3⟩ 61=0 := by decide +kernel
private theorem tree15 : check ⟨0,1,1,2,4⟩ 99=0 := by decide +kernel
private theorem tree16 : check ⟨0,1,2,2,2⟩ 59=0 := by decide +kernel
private theorem tree17 : check ⟨0,1,2,2,3⟩ 125=0 := by decide +kernel
private theorem tree18 : check ⟨0,1,2,3,3⟩ 147=0 := by decide +kernel
private theorem tree19 : check ⟨0,1,2,3,4⟩ 172=0 := by decide +kernel

theorem exhausted {p : V} (h : p∈representatives) :
    ∃n,n≤172 ∧ check p n=0 := by
  simp only [representatives,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,by decide,tree0⟩
  · exact ⟨_,by decide,tree1⟩
  · exact ⟨_,by decide,tree2⟩
  · exact ⟨_,by decide,tree3⟩
  · exact ⟨_,by decide,tree4⟩
  · exact ⟨_,by decide,tree5⟩
  · exact ⟨_,by decide,tree6⟩
  · exact ⟨_,by decide,tree7⟩
  · exact ⟨_,by decide,tree8⟩
  · exact ⟨_,by decide,tree9⟩
  · exact ⟨_,by decide,tree10⟩
  · exact ⟨_,by decide,tree11⟩
  · exact ⟨_,by decide,tree12⟩
  · exact ⟨_,by decide,tree13⟩
  · exact ⟨_,by decide,tree14⟩
  · exact ⟨_,by decide,tree15⟩
  · exact ⟨_,by decide,tree16⟩
  · exact ⟨_,by decide,tree17⟩
  · exact ⟨_,by decide,tree18⟩
  · exact ⟨_,by decide,tree19⟩

end Rule30.TrackQuorum.DFA.Five
