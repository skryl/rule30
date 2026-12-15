import Rule30.HiddenTileIvyReserve

/-! The reserve survives any number of table returns. A single
missed copy leaves exactly the older waiting item. A later
deletion then exhausts the queue for good. -/
namespace Rule30.HiddenTile.Ivy.Fifo.Reserve
open Twig (Strike state input)

variable {x : Row} {n k d j : Nat}

theorem shortUnary (n : Nat) : Unary (program n) [true] := by
  intro i
  rw [short,single]
  split <;> simp [unary]

theorem longUnary (n : Nat) : Unary (program n) [true,true] := by
  intro i
  rw [long,full]
  split <;> simp [unary]

theorem runs (n : Nat) : ¬ Halts CTS.next CTS.halted (CTS.initial (program n) [true,true]) := by
  rintro ⟨i,e⟩
  change line (program n) [true,true] i=[] at e
  rw [long,full] at e
  split at e <;> contradiction

theorem dies (n : Nat) : Ended (program n) [true] (n+1) := by
  intro i
  rw [short,single]
  split <;> simp <;> omega

theorem alive (g : Loaded x (program n) [true,true]) (k : Nat) : occupied x k := by
  rw [g.present (longUnary n).fits,long,full]
  split <;> rfl

theorem copy (a : k%(n+2)<n) : line (program n) [true,true] k=[true,true] := by
  rw [long,full,if_neg (by omega)]

theorem future (a : k%(n+2)<n) (u : Nat) :
    revised (program n) [true,true] k u=single n (k%(n+2)+1+u) := by
  rw [revised,copy a]
  induction u with
  | zero => rw [single,if_pos (by omega)];rfl
  | succ u ih =>
    rw [rest,ih,single,single]
    by_cases e : k%(n+2)+1+u≤n
    · have m : (k+1+u)%(n+2)=k%(n+2)+1+u := by
        rw [Nat.add_assoc,←Nat.mod_add_mod k (n+2) (1+u),
          Nat.mod_eq_of_lt (by omega),Nat.add_assoc]
      rw [rule,m,if_pos e]
      by_cases f : k%(n+2)+1+u<n
      · rw [if_pos f,if_pos (by omega)];rfl
      rw [if_neg f,if_pos (by omega),if_neg (by omega)]
      rfl
    rw [if_neg e,if_neg (by omega)]
    rfl

theorem delayed (g : Loaded x (program n) [true,true]) (a : k%(n+2)<n)
    (v : Strike d j) (u : Nat) :
    read (veto x k d j) (k+1+u)=(if u<n-k%(n+2) then [true] else []) ∧
    (emptyAt (veto x k d j) 0 (anchor (k+1+u)+65) ↔ n-k%(n+2)≤u) := by
  rw [g.replay (guarded n) rfl (alive g k) v,
    g.replayEmpty (guarded n) rfl (alive g k) v,future a,single]
  by_cases e : u<n-k%(n+2)
  · rw [if_pos (by omega),if_pos e]
    simp
    omega
  rw [if_neg (by omega),if_neg e]
  simp
  omega

end Rule30.HiddenTile.Ivy.Fifo.Reserve
