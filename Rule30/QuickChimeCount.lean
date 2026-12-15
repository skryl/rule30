import Rule30.QuickChimeGap

/-! At the optimal span even a general predicate must inspect at
least 277 predetermined offsets. The endpoint and internal lower
bounds are independent of which boolean logic the predicate uses. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Recur.Ear
open Rule30.HiddenTile.Oak (wave)
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

variable {p : Judge} {s : List Nat}

private theorem regular (i : Nat) (l : 8≤i) : wave false i=tone i := by
  by_cases m : i<53
  · exact (by decide +kernel : ∀j : Fin 53,8≤j.val → wave false j.val=tone j.val) ⟨i,m⟩ l
  exact tail _ _ (by omega)

theorem slice (e : exactFor 149218 p) (v : uses p s) (k : Nat) (h : k<272) :
    ∃i∈s,53+101*k≤i ∧ i≤60+101*k := by
  obtain ⟨i,m,_,a,b,c⟩ := must e v (d:=53+101*k) (by omega) (by omega)
  refine ⟨i,m,a,?_⟩
  apply Nat.le_of_not_gt
  intro g
  rw [value,if_pos (by omega),tail _ _ (by omega),regular _ (by omega),
    tone,tone,show (48+i)%101=(i-(53+101*k))%101 by omega] at c
  contradiction


theorem extra (e : exactFor 149218 p) (v : uses p s) (i j : Nat)
    (a : 27432≤i) (b : i<149217) (c : 27432≤j) (d : j<149217) :
    ∃k∈s,27432≤k ∧ k<149217 ∧ k≠i ∧ k≠j := by
  obtain ⟨u,l,h,x,y⟩ := avoid a b c d
  obtain ⟨k,m,_,g⟩ := must e v (by omega) h
  exact ⟨k,m,Nat.le_trans l g.1,by have := g.2.1;omega,
    fun q => x (q ▸ g),fun q => y (q ▸ g)⟩

private theorem lower (s : List Nat) (n : Nat) (z : 0∈s)
    (g : ∀k<n,∃i∈s,53+101*k≤i ∧ i≤60+101*k) : n+1≤s.length := by
  induction n generalizing s with
  | zero =>
    cases s with
    | nil => contradiction
    | cons => simp
  | succ n ih =>
    obtain ⟨i,h,l,_⟩ := g n (by omega)
    have r : n+1≤(s.erase i).length := by
      apply ih _ ((List.mem_erase_of_ne (by omega)).mpr z)
      intro j u
      obtain ⟨k,m,a,b⟩ := g j (by omega)
      exact ⟨k,(List.mem_erase_of_ne (by omega)).mpr m,a,b⟩
    rw [List.length_erase_of_mem h] at r
    omega


theorem atLeast (e : exactFor 149218 p) (v : uses p s) : 277≤s.length := by
  obtain ⟨i,mi,ai,bi,_,_⟩ := extra e v 27432 27432 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨j,mj,aj,bj,ji,_⟩ := extra e v i i ai bi ai bi
  obtain ⟨k,mk,ak,bk,ki,kj⟩ := extra e v i j ai bi aj bj
  have keep (x : Nat) (m : x∈s) (lx : x<27432) :
      x∈((((s.erase i).erase j).erase k).erase 149217) := by
    rw [List.mem_erase_of_ne (by omega),List.mem_erase_of_ne (by omega),
      List.mem_erase_of_ne (by omega),List.mem_erase_of_ne (by omega)]
    exact m
  have r := lower _ 272 (keep 0 (ends e v).1 (by decide)) (by
    intro u g
    obtain ⟨x,m,l,h⟩ := slice e v u g
    exact ⟨x,keep x m (by omega),l,h⟩)
  have my : j∈s.erase i := (List.mem_erase_of_ne ji).mpr mj
  have mz : k∈(s.erase i).erase j :=
    (List.mem_erase_of_ne kj).mpr ((List.mem_erase_of_ne ki).mpr mk)
  have endmem : 149217∈((s.erase i).erase j).erase k := by
    rw [List.mem_erase_of_ne (by omega),List.mem_erase_of_ne (by omega),List.mem_erase_of_ne (by omega)]
    exact (ends e v).2
  rw [List.length_erase_of_mem endmem,List.length_erase_of_mem mz,
    List.length_erase_of_mem my,List.length_erase_of_mem mi] at r
  omega


def offsets : List Nat := [0,149217,60562,60590,60599] ++ (List.range 272).map rowTap

theorem attained : offsets.length=277 ∧ uses mask offsets := by
  refine ⟨by simp [offsets],?_⟩
  intro f g q a
  have same (i : Nat) (m : i∈offsets) :
      (if l : i<149218 then f ⟨i,l⟩ else false) =
        (if l : i<149218 then g ⟨i,l⟩ else false) := by
    split
    · exact q _ m
    rfl
  unfold mask tests at a ⊢
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact (same 0 (by simp [offsets])).symm.trans a.1
  · exact (same 149217 (by simp [offsets])).symm.trans a.2.1
  · exact (same 60562 (by simp [offsets])).symm.trans a.2.2.1
  · exact (same 60590 (by simp [offsets])).symm.trans a.2.2.2.1
  · exact (same 60599 (by simp [offsets])).symm.trans a.2.2.2.2.1
  intro i h
  have m : rowTap i∈offsets :=
    List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨i,List.mem_range.mpr h,rfl⟩))
  exact (same _ m).symm.trans (a.2.2.2.2.2 i h)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Recur.Ear
