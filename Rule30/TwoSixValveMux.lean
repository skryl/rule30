import Rule30.TwoSixValveLoaderFast

/-!
Choose arrival slots for the travelling tests so that all levels
from 2 onward share one read port. A used slot forbids its later
copies modulo the period. The first two tests use dedicated cells.
-/
namespace Rule30.Two.Six.Valve.Mux

def conflict (xs : List Nat) (t : Nat) : Bool :=
  (List.finRange xs.length).any fun j =>
    decide (2≤j.val ∧ xs[j.val]<t ∧ 2^j.val ∣ t-xs[j.val])

def slots : Nat → List Nat
  | 0 => []
  | t+1 => let xs := slots t; if conflict xs t then xs else xs++[t]

variable {xs ys : List Nat} {a b i j t : Nat}

theorem blocked :
    conflict xs t=true ↔ ∃ j, ∃ l : j<xs.length, 2≤j ∧ xs[j]<t ∧ 2^j ∣ t-xs[j] := by
  have mem (j : Fin xs.length) : j∈List.finRange xs.length :=
    List.mem_iff_getElem.mpr ⟨j.val,by rw [List.length_finRange];exact j.isLt,by rw [List.getElem_finRange];rfl⟩
  simp only [conflict,List.any_eq_true,mem,true_and,decide_eq_true_eq]
  exact ⟨fun ⟨j,h⟩ => ⟨j.val,j.isLt,h⟩,fun ⟨j,l,h⟩ => ⟨⟨j,l⟩,h⟩⟩

theorem monotone (h : xs<+:ys) (g : conflict xs t=true) : conflict ys t=true := by
  obtain ⟨j,l,x,y,z⟩ := blocked.mp g
  refine blocked.mpr ⟨j,Nat.lt_of_lt_of_le l h.length_le,x,?_⟩
  rw [←h.getElem l]
  exact ⟨y,z⟩

theorem more (t : Nat) : slots t<+:slots (t+1) := by
  rw [slots]
  split
  · exact List.prefix_rfl
  exact List.prefix_append ..

theorem grows (l : a≤b) : slots a<+:slots b := by
  induction b with
  | zero => rw [show a=0 by omega];exact List.prefix_rfl
  | succ b ih =>
    by_cases h : a=b+1
    · rw [h];exact List.prefix_rfl
    exact (ih (by omega)).trans (more b)

theorem coverage (l : a<t) : a∈slots t ∨ conflict (slots t) a=true := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases e : a=t
    · subst a
      cases h : conflict (slots t) t with
      | true => exact Or.inr (monotone (more t) h)
      | false => exact Or.inl (by simp [slots,h])
    rcases ih (by omega) with h|h
    · exact Or.inl ((more t).subset h)
    exact Or.inr (monotone (more t) h)

/-- A finite cover of the unavailable slots. -/
def copies (t : Nat) : Nat → List Nat → List Nat
  | _, [] => []
  | i, x::xs =>
    if i<2 then copies t (i+1) xs
    else (List.range (t/2^i)).map (fun k => x+(k+1)*2^i) ++ copies t (i+1) xs

theorem listed (l : j<xs.length) (c : 2≤i+j) (x : xs[j]<a)
    (d : 2^(i+j) ∣ a-xs[j]) (b : a<t) : a∈copies t i xs := by
  induction xs generalizing i j with
  | nil => simp at l
  | cons y ys ih =>
    cases j with
    | zero =>
      simp only [Nat.add_zero,List.getElem_cons_zero] at c x d
      rw [copies,if_neg (by omega),List.mem_append]
      obtain ⟨k,g⟩ := d
      have r : 0<k := by
        by_cases e : k=0
        · rw [e,Nat.mul_zero] at g;omega
        omega
      have u : k≤t/2^i := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr
        (by rw [Nat.mul_comm];omega)
      refine Or.inl (List.mem_map.mpr ⟨k-1,List.mem_range.mpr (by omega),?_⟩)
      rw [Nat.sub_add_cancel r,Nat.mul_comm];omega
    | succ j =>
      simp only [List.length_cons,List.getElem_cons_succ] at l x d
      rw [show i+(j+1)=i+1+j by omega] at d
      have e := ih (i:=i+1) (j:=j) (by omega) (by omega) x d
      rw [copies]
      split
      · exact e
      exact List.mem_append.mpr (Or.inr e)

theorem excess (t i : Nat) (xs : List Nat) : (copies t i xs).length≤(2*t)/2^i := by
  induction xs generalizing i with
  | nil => simp [copies]
  | cons y ys ih =>
    have f := ih (i+1)
    rw [Nat.pow_succ, Nat.mul_comm (2^i),Nat.mul_div_mul_left _ _ (by decide)] at f
    have g : 2*(t/2^i)≤(2*t)/2^i := by
      apply (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
    rw [copies]
    split
    · omega
    rw [List.length_append,List.length_map,List.length_range]
    omega

theorem half (xs : List Nat) (t : Nat) : (copies t 0 xs).length≤t/2 := by
  match xs with
  | [] => simp [copies]
  | [_] => simp [copies]
  | _::_::v =>
    change (copies t 2 v).length≤t/2
    have h := excess t 2 v
    rw [show 2^2=4 from rfl] at h
    omega

theorem cover_size (h : ∀ q<t, q∈xs) : t≤xs.length := by
  induction t generalizing xs with
  | zero => omega
  | succ t ih =>
    have b := h t (by omega)
    have p := ih (xs:=xs.erase t) (fun k l => (List.mem_erase_of_ne (by omega)).mpr (h k (by omega)))
    rw [List.length_erase_of_mem b] at p
    have q := List.length_pos_of_mem b
    omega

theorem enough (i : Nat) : i<(slots (2*i+1)).length := by
  let t := 2*i+1
  have h : t≤(slots t++copies t 0 (slots t)).length := by
    apply cover_size
    intro q l
    rcases coverage l with e|e
    · exact List.mem_append.mpr (Or.inl e)
    obtain ⟨j,p,x,y,z⟩ := blocked.mp e
    exact List.mem_append.mpr (Or.inr (listed p (by omega) y (by simpa using z) l))
  rw [List.length_append] at h
  have y := half (slots t) t
  unfold t at *
  omega

end Rule30.Two.Six.Valve.Mux
