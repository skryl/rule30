import Rule30.SelectorLower

/-!
There are 2^k data bits and k address bits. A raw one-site output
cannot be earlier than tick ceil((2^k+k)/2) for any positive k.
-/
namespace Rule30.Selector.Lower

variable {k t : Nat} {i : Int}

private theorem count {α : Type} {u v : List α}
    (d : u.Nodup) (h : u ⊆ v) : u.length ≤ v.length := by
  classical
  induction u generalizing v with
  | nil => exact Nat.zero_le _
  | cons x u ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp d
    have m : x ∈ v := h (List.mem_cons_self)
    have e := List.length_erase_of_mem m
    have g : u ⊆ v.erase x := by
      intro y w
      rw [List.mem_erase_of_ne (by intro eq;subst y;contradiction)]
      exact h (List.mem_cons_of_mem _ w)
    have l := ih b g
    have p : 0<v.length := List.length_pos_of_mem m
    simp only [List.length_cons]
    omega

def needed (k : Nat) : List (Input k) :=
  (addresses k).map Input.data ++ List.ofFn Input.index

theorem distinct (k : Nat) : (needed k).Nodup := by
  rw [needed,List.Nodup,List.pairwise_append]
  refine ⟨?_,?_,?_⟩
  · apply List.pairwise_map.mpr
    refine List.Pairwise.imp ?_ (unique k)
    intro a b ne e
    exact ne (Input.data.inj e)
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj l e
    rw [List.getElem_ofFn,List.getElem_ofFn] at e
    exact (Nat.ne_of_lt l) (congrArg Fin.val (Input.index.inj e))
  intro a ha b hb h
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨_,rfl⟩ := List.mem_ofFn.mp hb
  contradiction

/-- This cost is for table lookup with variable data as well as
variable address bits. The layout may repeat any of the inputs. -/
theorem ticks (hk : 0<k) {board : Val k → Row} {site : Int → Input k}
    (h : Local board site) (ok : ∀v, run (board v) t i = answer v) :
    2^k+k≤2*t := by
  let slots := List.ofFn fun j : Fin (2*t) => site (i-↑t+1+↑j.val)
  have covers : needed k ⊆ slots := by
    intro q _
    obtain ⟨j,l,r,e⟩ := interior h q (sensitive hk q) ok
    refine List.mem_ofFn.mpr ⟨⟨(j-(i-↑t+1)).toNat, by omega⟩,?_⟩
    change site (i-↑t+1+↑(j-(i-↑t+1)).toNat)=q
    rwa [show i-↑t+1+↑(j-(i-↑t+1)).toNat=j by omega]
  simpa only [needed,slots,List.length_append,List.length_map,List.length_ofFn,size]
    using count (distinct k) covers

end Rule30.Selector.Lower
