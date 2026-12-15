import Rule30.QuickIslandsRingWrites

/-! If the first payload begins in phase 0 or 3 modulo 6,
every one regenerates the same six-symbol block. Each later
pass then revisits exactly the same configuration. -/
namespace Rule30.Quick.Islands.Ring.Tag

def mass : Tape → Nat
  | [] => 0
  | b::w => mass w+if b then 1 else 0

def stock : Nat → Tape
  | 0 => []
  | n+1 => V++stock n

theorem stock_end (n : Nat) : stock n++V=stock (n+1) := by
  induction n with
  | zero => simp [stock]
  | succ n ih => rw [stock,List.append_assoc,ih];rfl

theorem empty (p k : Nat) : go (cfg p []) k=cfg p [] := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

theorem born (p q : Nat) (a : p%3=0) :
    generated p (rules (q%6))=V := by
  have equal (w : Tape) (i j : Nat) (e : i%6=j%6) :
      generated i w=generated j w := by
    induction w generalizing i j with
    | nil => rfl
    | cons b w ih => rw [generated,generated,e,ih (i+1) (j+1) (by omega)]
  have check : ∀ i : Fin 6, ∀ j : Fin 6,
      i.val%3=0 → generated i.val (rules j.val)=V := by decide +kernel
  rw [equal _ p (p%6) (by omega)]
  exact check ⟨p%6,by omega⟩ ⟨q%6,by omega⟩ (by change (p%6)%3=0;omega)

theorem reproduce (p q : Nat) (w : Tape) (a : p%3=0) :
    generated p (generated q w)=stock (mass w) := by
  induction w generalizing p q with
  | nil => rfl
  | cons b w ih =>
    rw [generated,mass,concat]
    cases b
    · simp only [Bool.false_eq_true,if_false,generated,List.nil_append,List.length_nil,
        Nat.add_zero]
      exact ih _ _ a
    rw [if_pos rfl,if_pos rfl,born _ _ a,ih _ _ (by rw [length_rule,span];split <;> omega)]
    rfl

theorem rotate (p n : Nat) (a : p%3=0) :
    go (cfg p (stock (n+1))) 6=cfg p (stock (n+1)) := by
  have g := drain p V (stock n)
  have y : generated p V=V := born p 2 a
  rw [y,stock_end,show V.length=6 by rfl,same (show (p+6)%6=p%6 by omega)] at g
  exact g

theorem tail (p n k : Nat) (a : p%3=0) :
    target.marked (go (cfg p (stock n)) k) ↔ 0<n ∧ p%6=3 ∧ k%6=2 := by
  cases n with
  | zero =>
    rw [stock,empty]
    exact iff_of_false (fun m => by have := m.2;contradiction) (by omega)
  | succ n =>
    have q (j : Nat) : go (cfg p (stock (n+1))) (6*j)=cfg p (stock (n+1)) := by
      induction j with
      | zero => rfl
      | succ j ih => rw [Nat.mul_succ,add,ih,rotate _ _ a]
    have m : go (cfg p (stock (n+1))) k=go (cfg p (stock (n+1))) (k%6) := by
      calc
        _ = go (cfg p (stock (n+1))) (6*(k/6)+k%6) := by rw [Nat.div_add_mod]
        _ = _ := by rw [add,q]
    rw [m,stock,check _ _ _ _ (by change k%6<6;omega)]
    have e : V[k%6]?=some true ↔ k%6=2 := rule_one 2 _
    rw [e]
    omega

theorem repeating (w : Tape) (a : w.length%3=0) (k : Nat) :
    target.marked (source w (final w+k)) ↔ 0<mass w ∧ final w%6=3 ∧ k%6=2 := by
  have y : final w%3=0 := by
    have := length_mod 0 w
    unfold final payload
    omega
  rw [source,add]
  change target.marked (go (source w (final w)) k) ↔ _
  rw [consume,payload,reproduce _ _ _ a,tail _ _ _ y]

end Rule30.Quick.Islands.Ring.Tag
