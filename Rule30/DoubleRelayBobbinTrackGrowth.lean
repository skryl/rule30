import Rule30.DoubleRelayBobbinTrackInputCost

/-! A live pass at least doubles the number of framed symbols. The
padding alone reproduces at the much larger capacity factor. A
half-width lane creates that many padding symbols per old symbol. -/
namespace Rule30.DoubleRelay.Bobbin.Track
set_option Elab.async false
variable {α : Type}

def padding : List (Sym α) → Nat
  | [] => 0
  | .junk::v => padding v + 1
  | _::v => padding v

theorem padding_add (v w : List (Sym α)) : padding (v++w)=padding v+padding w := by
  induction v with
  | nil => simp [padding]
  | cons s v ih => cases s <;> simp only [List.cons_append,padding,ih] <;> omega

theorem padding_replicate (n : Nat) : padding (α:=α) (List.replicate n .junk)=n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,padding,ih]

theorem padding_le (v : List (Sym α)) : padding v≤v.length := by
  induction v with
  | nil => exact Nat.le_refl _
  | cons s v ih => cases s <;> simp only [List.length_cons,padding] <;> omega

namespace Alphabet
variable (a : Alphabet α) (c : Controller α)

theorem min_room (l : Lane) : a.capacity c≤a.room c l := by
  rw [room,Nat.le_div_iff_mul_le (l.positive a.base),size,Nat.mul_comm]
  exact Nat.mul_le_mul_right _ (by cases l <;> simp only [Lane.stride] <;> omega)

theorem more_room {l : Lane} (e : l.stride a.B=8*a.B) :
    2*a.capacity c≤a.room c l := by
  rw [room,Nat.le_div_iff_mul_le (l.positive a.base),e,size,Nat.mul_comm,
    ←Nat.mul_assoc,show 8*a.B*2=16*a.B by omega]
  exact Nat.le_refl _

theorem pad_bound (l : Lane) (s : Sym α) :
    a.extra c l s≤padding (expand c (a.extra c) l s) := by
  have step (z : Sym α) (v : List (Sym α)) : padding v≤padding (z::v) := by
    cases z <;> simp [padding]
  cases s
  · rw [expand,padding_replicate];exact Nat.le_refl _
  all_goals
    simp only [expand]
    apply Nat.le_trans _ (step _ _)
    rw [padding_add,padding_replicate]
    exact Nat.le_add_right _ _

theorem extra_bound {l : Lane} {s : Sym α} (h : ok c l s=true)
    (e : l.stride a.B=8*a.B) : a.capacity c≤a.extra c l s := by
  have d : (a.left c l s).length+(a.right c l s).length≤a.capacity c :=
    fold_high (List.mem_map.mpr ⟨(l,s),(a.mem_slots c l s).mpr h,rfl⟩)
  have b := a.more_room c e
  cases s <;> simp only [extra] <;> omega

theorem expanded (l : Lane) (s : Sym α) :
    2≤(expand c (a.extra c) l s).length := by
  obtain ⟨u,y,h,_⟩ := parts_right c l s
  by_cases b : s=.junk
  · subst s
    have := a.capacity_min c
    have := a.min_room c l
    simp only [expand,List.length_replicate,extra]
    omega
  cases s <;> first | contradiction | (simp only [expand,h,List.length_cons,List.length_append];omega)

theorem growth {l : Lane} {v t : List (Sym α)} (r : Trace c (a.extra c) l v t) :
    v.length*2≤t.length ∧ padding v*a.capacity c≤padding t ∧
      (l.stride a.B=8*a.B → v.length*a.capacity c≤padding t) := by
  induction r with
  | @last l h =>
    have e : ok c l .last=true := by rcases h with rfl|rfl|rfl <;> rfl
    change 1*2≤_ ∧ 0*a.capacity c≤_ ∧ (_ → 1*a.capacity c≤_)
    rw [Nat.one_mul,Nat.zero_mul,Nat.one_mul]
    exact ⟨a.expanded c l .last,Nat.zero_le _,fun u =>
      Nat.le_trans (a.extra_bound c e u) (a.pad_bound c l .last)⟩
  | @cons l s v t h _ ih =>
    rw [List.length_cons,Nat.succ_mul,List.length_append,padding_add,Nat.succ_mul v.length (a.capacity c)]
    refine ⟨?_,?_,?_⟩
    · rw [Nat.add_comm (_*2)]
      exact Nat.add_le_add (a.expanded c l s) ih.1
    · have d := a.pad_bound c l s
      have bound := a.min_room c l
      have q := ih.2.1
      cases s <;> simp only [padding,Nat.succ_mul] <;>
        first | omega | (rw [extra] at d;omega)
    intro e
    rw [Nat.add_comm (_*a.capacity c)]
    exact Nat.add_le_add
      (Nat.le_trans (a.extra_bound c (legal_ok h) e) (a.pad_bound c l s))
      (ih.2.2 ((legal_stride h _).trans e))

end Alphabet
end Rule30.DoubleRelay.Bobbin.Track
