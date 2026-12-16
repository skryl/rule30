import Rule30.CollisionLine

/-! Every rectangle specializes to two X thresholds and a
running flag. The fixed Y tests can be removed. Truncating the
unary input to the instruction budget gives exactly the same row. -/
namespace Rule30.Collision.Tree.Ranges.Line
open Polynomial
variable {Q : Type}

theorem unchanged (p : Q → Two.Instr Q) (k : Nat) (i : Q) (x y : Stack)
    (hy : y.closed=true) (e : Entry) (h : e∈plan p k i x y) :
    e.y.used=y.used ∧ e.y.closed=true := by
  induction k generalizing i x y with
  | zero =>
    rw [plan,List.mem_singleton] at h
    rw [h];exact ⟨rfl,hy⟩
  | succ k ih =>
    rw [plan] at h
    cases r : p i with
    | halt =>
      simp only [r,List.mem_singleton] at h
      rw [h];exact ⟨rfl,hy⟩
    | incX j => simp only [r] at h;exact ih j x.more y hy h
    | incY j => simp only [r] at h;exact ih j x y.more hy h
    | decX a b =>
      simp only [r,debit] at h
      split at h
      · exact ih a x.less y hy h
      split at h
      · exact ih b x y hy h
      rcases List.mem_append.mp h with h|h
      · exact ih a x.high y hy h
      exact ih b x.low y hy h
    | decY a b =>
      simp only [r,debit,hy,if_true] at h
      split at h
      · exact ih a x y.less hy h
      exact ih b x y hy h

def bind (n : Nat) (e : Entry) : Term := ⟨false,[lower e.x n,upper e.x n,e.moving]⟩
def data (p : Q → Two.Instr Q) (k : Nat) (i : Q) (n : Nat) :=
  (list p k i).map (bind n)
def row (p : Q → Two.Instr Q) (k : Nat) (i : Q) (n : Nat) := install (data p k i n)

theorem same (p : Q → Two.Instr Q) (k : Nat) (i : Q) (n : Nat) :
    value (data p k i n)=total n 0 (list p k i) := by
  unfold data total value terms
  rw [List.map_map,List.map_map]
  congr 1
  apply List.map_congr_left
  intro e h
  have ⟨a,b⟩ := unchanged p k i origin blank rfl e h
  simp [bind,entry,Term.value,lower,upper,a,b,blank]

theorem answer (p : Q → Two.Instr Q) (k : Nat) (i : Q) (n : Nat) :
    value (data p k i n)=↑(running p ⟨i,n,0⟩ k).toNat := by
  rw [same,list,evaluated]
  have u : amount origin n=n := by simp [amount,origin]
  have h : contains origin n=true := by simp [contains,origin,lower,upper]
  rw [credit,h,u,show contains blank 0=true by rfl,
    show amount blank 0=0 by rfl,result]
  cases running p ⟨i,n,0⟩ k <;> rfl

theorem used (a d : Nat) (b : Band) (h : b∈cover a d) :
    b.1≤a+d ∧ (b.2=true → b.1<a+d) := by
  induction d generalizing a with
  | zero => simp only [cover,List.mem_singleton] at h;rw [h];simp
  | succ d ih =>
    rw [cover] at h
    rcases List.mem_append.mp h with h|h
    · have z := ih (a+1) h
      rw [show a+(d+1)=a+1+d by omega];exact z
    rw [List.mem_singleton] at h
    rw [h]
    simp

theorem slots (p : Q → Two.Instr Q) (k : Nat) (i : Q) (e : Entry) (h : e∈list p k i) :
    e.x.used≤k ∧ (e.x.closed=true → e.x.used<k) := by
  obtain ⟨d,l,z⟩ := segment p k i
  have u : band e∈cover 0 d := z ▸ List.mem_map_of_mem h
  have t := used 0 d (band e) u
  unfold band at t
  dsimp only at t
  exact ⟨by omega,fun c => by have := t.2 c;omega⟩

theorem capped (p : Q → Two.Instr Q) (k : Nat) (i : Q) (n : Nat) :
    row p k i (min k n)=row p k i n := by
  have h : data p k i (min k n)=data p k i n := by
    apply List.map_congr_left
    intro e h
    obtain ⟨u,v⟩ := slots p k i e h
    have a : lower e.x (min k n)=lower e.x n := by
      apply Bool.eq_iff_iff.mpr
      by_cases l : k≤n
      · rw [Nat.min_eq_left l];simp [lower,u,Nat.le_trans u l]
      rw [Nat.min_eq_right (by omega)]
    have b : upper e.x (min k n)=upper e.x n := by
      unfold upper
      split
      · apply Bool.eq_iff_iff.mpr
        rename_i c
        have z := v c
        by_cases l : k≤n
        · rw [Nat.min_eq_left l];simp;omega
        rw [Nat.min_eq_right (by omega)]
      rfl
    rw [bind,bind,a,b]
  rw [row,row,h]

end Rule30.Collision.Tree.Ranges.Line
