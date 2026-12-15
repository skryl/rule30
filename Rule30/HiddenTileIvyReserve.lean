import Rule30.HiddenTileIvyFirst

/-! An unbounded family of programs. After n copies there is
one deletion then one two-symbol write. The surviving queue
maintains a reserve. Neither the phase nor the control stream
is changed when the reserve is removed. -/
namespace Rule30.HiddenTile.Ivy.Fifo.Reserve

def program (n : Nat) : CTS.Program where
  size := n+2
  positive := by omega
  rules i := if i.val<n then [true] else if i.val=n then [] else [true,true]

def full (n k : Nat) := if k%(n+2)=n+1 then [true] else [true,true]
def single (n k : Nat) := if k≤n then [true] else []

variable {n k : Nat}

theorem rule (n k : Nat) : table (program n) k=
    if k%(n+2)<n then [true] else if k%(n+2)=n then [] else [true,true] := rfl

theorem atStart (a : k<n) : table (program n) k=[true] := by
  rw [rule,Nat.mod_eq_of_lt (by omega),if_pos a]

theorem delete (n : Nat) : table (program n) n=[] := by
  rw [rule,Nat.mod_eq_of_lt (by omega),if_neg (by omega),if_pos rfl]

theorem before (h : k%(n+2)=n+1) : 0<k ∧ (k-1)%(n+2)=n := by
  have u : n+1≤k := h ▸ Nat.mod_le k (n+2)
  have e := Nat.mod_add_mod (k-1) (n+2) 1
  have z := Nat.mod_lt (k-1) (show 0<n+2 by omega)
  rw [Nat.sub_add_cancel (by omega),h] at e
  constructor
  · omega
  by_cases b : (k-1)%(n+2)+1<n+2
  · rw [Nat.mod_eq_of_lt b] at e
    omega
  rw [show (k-1)%(n+2)+1=n+2 by omega,Nat.mod_self] at e
  omega

theorem guarded (n : Nat) : Guarded (program n) := by
  intro k
  rw [rule]
  split
  · exact ⟨rfl,by simp⟩
  split
  · exact ⟨rfl,by simp⟩
  refine ⟨rfl,fun _ => ?_⟩
  have h := Nat.mod_lt k (show 0<n+2 by omega)
  obtain ⟨a,b⟩ := before (show k%(n+2)=n+1 by omega)
  exact ⟨a,by rw [rule,b,if_neg (by omega),if_pos rfl]⟩

theorem short (n k : Nat) : line (program n) [true] k=single n k := by
  induction k with
  | zero => rw [single,if_pos (by omega)];rfl
  | succ k ih =>
    rw [tick,ih,single,single]
    rcases Nat.lt_trichotomy k n with l|rfl|l
    · rw [atStart l,if_pos (by omega),if_pos (by omega)];rfl
    · rw [delete,if_pos (by omega),if_neg (by omega)];rfl
    rw [if_neg (by omega),if_neg (by omega)];rfl

theorem long (n k : Nat) : line (program n) [true,true] k=full n k := by
  induction k with
  | zero => rw [full,Nat.zero_mod,if_neg (by omega)];rfl
  | succ k ih =>
    rw [tick,ih,full,full,rule,←Nat.mod_add_mod k (n+2) 1]
    have h := Nat.mod_lt k (show 0<n+2 by omega)
    rcases Nat.lt_trichotomy (k%(n+2)) n with l|l|l
    · rw [Nat.mod_eq_of_lt (show k%(n+2)+1<n+2 by omega),
        if_pos l,if_neg (by omega),if_neg (by omega)];rfl
    · rw [l,Nat.mod_eq_of_lt (show n+1<n+2 by omega),
        if_neg (by omega),if_pos rfl,if_neg (by omega),if_pos rfl];rfl
    rw [show k%(n+2)=n+1 by omega,Nat.mod_self,
      if_neg (by omega),if_neg (by omega),if_pos rfl,if_neg (by omega)]
    rfl

end Rule30.HiddenTile.Ivy.Fifo.Reserve
