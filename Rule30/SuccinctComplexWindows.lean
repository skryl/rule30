import Rule30.SuccinctCode

/-! A single repetition tree has at most k times its code length
distinct contiguous k-bit windows for every positive k. Each join
and each repeat boundary contributes at most k new starting phases. -/
namespace Rule30.Succinct.Complex.Windows
set_option maxHeartbeats 2700000
set_option Elab.async false

def sample (w : Word) (k i : Nat) := fun j : Fin k => w.bit (i+j.val)

def cross (k n : Nat) := (List.range k).map fun j => n-(j+1)

def sites (k : Nat) : Word → List Nat
  | .lit v => List.range v.length
  | .join u v => sites k u ++ (sites k v).map (u.width+·) ++ cross k u.width
  | .copies _ v => sites k v ++ cross k v.width

theorem size (k : Nat) (p : 0<k) (w : Word) : (sites k w).length≤k*w.code.length := by
  induction w with
  | lit v =>
    have e := Nat.le_mul_of_pos_left (Word.lit v).code.length p
    rw [sites,List.length_range]
    apply Nat.le_trans _ e
    simp [Word.code]
    omega
  | join u v a b =>
    simp only [sites,cross,List.length_append,List.length_map,List.length_range,
      Word.code,List.length_cons,Nat.mul_add,Nat.mul_one]
    omega
  | copies n v a =>
    simp only [sites,cross,List.length_append,List.length_map,List.length_range,
      Word.code,List.length_cons,Nat.mul_add,Nat.mul_one]
    omega

theorem crossing {i n k : Nat} (a : i<n) (b : n<i+k) : i∈cross k n :=
  List.mem_map.mpr ⟨n-i-1,List.mem_range.mpr (by omega),by omega⟩

theorem early (u v : Word) (i : Nat) (l : i<u.width) :
    (Word.join u v).bit i=u.bit i := by rw [Word.bit,Word.lookup,if_pos l];rfl

theorem late (u v : Word) (i : Nat) :
    (Word.join u v).bit (u.width+i)=v.bit i := by
  rw [Word.bit,Word.lookup,if_neg (by omega),Nat.add_sub_cancel_left];rfl

theorem cover (k : Nat) (p : 0<k) (w : Word) (i : Nat) (l : i+k≤w.width) :
    ∃j∈sites k w,j+k≤w.width ∧ sample w k i=sample w k j := by
  induction w generalizing i with
  | lit v =>
    rw [Word.width] at l
    exact ⟨i,List.mem_range.mpr (by omega),l,rfl⟩
  | join u v a b =>
    rw [Word.width] at l
    rw [sites,Word.width]
    by_cases d : i+k≤u.width
    · obtain ⟨j,e,r,h⟩ := a i d
      refine ⟨j,by simp [e],by omega,?_⟩
      funext z
      rw [sample,sample,early _ _ _ (by omega),early _ _ _ (by omega)]
      exact congrFun h z
    by_cases e : i<u.width
    · exact ⟨i,List.mem_append_right _ (crossing e (by omega)),l,rfl⟩
    obtain ⟨j,t,r,h⟩ := b (i-u.width) (by omega)
    refine ⟨u.width+j,List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr
      ⟨j,t,rfl⟩)),by omega,?_⟩
    funext z
    rw [sample,sample,show i+z.val=u.width+(i-u.width+z.val) by omega,
      Nat.add_assoc u.width j,late,late]
    exact congrFun h z
  | copies n v a =>
    rw [Word.width] at l
    rw [sites,Word.width]
    have b : 0<v.width := Nat.pos_of_mul_pos_left (show 0<n*v.width by omega)
    have x := Nat.mod_lt i b
    have y := Nat.mod_le i v.width
    have z : v.width≤n*v.width := Nat.le_mul_of_pos_left v.width
      (Nat.pos_of_mul_pos_right (by omega : 0<n*v.width))
    by_cases e : i%v.width+k≤v.width
    · obtain ⟨j,t,r,h⟩ := a _ e
      refine ⟨j,List.mem_append_left _ t,by omega,?_⟩
      funext q
      rw [sample,sample,Word.copies_bit _ _ _ (by omega),Word.copies_bit _ _ _ (by omega),
        ←Nat.mod_add_mod i v.width q.val,
        Nat.mod_eq_of_lt (by omega : i%v.width+q.val<v.width),
        Nat.mod_eq_of_lt (by omega : j+q.val<v.width)]
      exact congrFun h q
    refine ⟨i%v.width,List.mem_append_right _ (crossing x (by omega)),by omega,?_⟩
    funext q
    rw [sample,sample,Word.copies_bit _ _ _ (by omega),Word.copies_bit _ _ _ (by omega),
      Nat.mod_add_mod]

theorem capacity {α : Type} (n : Nat) (v : List α) (f : Nat → α)
    (a : ∀i<n,f i∈v) (b : ∀i j,i<j → j<n → f i≠f j) : n≤v.length := by
  induction n generalizing v with
  | zero => omega
  | succ n ih =>
    obtain ⟨u,w,rfl⟩ := List.append_of_mem (a n (by omega))
    have h : ∀i<n,f i∈u++w := by
      intro i l
      have e := a i (by omega)
      have g := b i n l (by omega)
      simpa only [List.mem_append,List.mem_cons,g,false_or] using e
    have z := ih _ h (fun i j l r => b i j l (by omega))
    rw [List.length_append,List.length_cons]
    rw [List.length_append] at z
    omega

theorem bound (w : Word) (k n : Nat) (p : 0<k) (start : Nat → Nat)
    (l : ∀i<n,start i+k≤w.width)
    (d : ∀i j,i<j → j<n → sample w k (start i)≠sample w k (start j)) :
    n≤k*w.code.length := by
  have h := capacity n ((sites k w).map (sample w k)) (fun i => sample w k (start i))
    (by
      intro i e
      obtain ⟨j,a,_,b⟩ := cover k p w _ (l i e)
      exact List.mem_map.mpr ⟨j,a,b.symm⟩) d
  rw [List.length_map] at h
  exact Nat.le_trans h (size k p w)

end Rule30.Succinct.Complex.Windows
