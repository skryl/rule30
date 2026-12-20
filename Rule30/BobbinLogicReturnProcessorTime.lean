import Rule30.BobbinLogicReturnProcessorBinary

/-! A polynomial bound in individual binary commands. Internally,
the ten sweeps of a packet can at most double the high population
at each step, and completing a packet never increases it. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Query.Processor
open HiddenTile.Ivy.Fifo (Word line)
open Frame
set_option Elab.async false

variable {n k : Nat} {u v : Tape}

theorem singleBound (p : Digit) (u : Tape) : (send p u).ones.length≤2*u.length := by
  induction u generalizing p with
  | nil => exact Nat.le_refl _
  | cons d u ih =>
    have q := (show ∀p d,(put p d).length≤2 by decide) p d
    rw [send.cons,pre,List.length_append,List.length_cons]
    have := ih (Fifo.next p d)
    omega

theorem localBound (s : State) (t : Nat) : (turns s t).ones.length≤2^t*s.ones.length := by
  induction t with
  | zero => rw [Nat.pow_zero,Nat.one_mul];exact Nat.le_refl _
  | succ t ih =>
    rw [turns,turn,Nat.pow_succ,Nat.mul_comm (2^t),Nat.mul_assoc]
    exact Nat.le_trans (singleBound _ _) (Nat.mul_le_mul_left _ ih)

theorem Emits.checkpoint (g : Emits (blank n) u (spent n) v) (l : k≤n) :
    (turns ⟨1,u⟩ (10*k)).ones.length ≤ u.length := by
  induction k generalizing n u with
  | zero => rw [Nat.mul_zero];exact Nat.le_refl _
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [blank_one,spent_one] at g
      cases g with
      | @cons x y xs ys u' v' w f b g =>
        have s := Scale.closes (a:=u) (i:=phases (wait false)) (p:=1) (q:=1)
          (by rw [f.1];rfl)
        rw [f.2,phases_length] at s
        rw [Nat.mul_succ,Nat.add_comm,turns.add,s]
        exact Nat.le_trans (ih g (by omega)) b

theorem Emits.highs (g : Emits (blank n) u (spent n) v) (l : k≤10*n) :
    (turns ⟨1,u⟩ k).ones.length ≤ 512*u.length := by
  have q : 2^(k%10)≤512 := Nat.pow_le_pow_right (by decide)
    (show k%10≤9 by omega)
  have s := g.checkpoint (show k/10≤n by omega)
  have h := Nat.le_trans (localBound (turns ⟨1,u⟩ (10*(k/10))) (k%10)) (Nat.mul_le_mul q s)
  rwa [←turns.add,Nat.div_add_mod] at h

theorem childs (u : Tape) : (children u).length≤5*u.length := by
  induction u with
  | nil => exact Nat.le_refl _
  | cons d u ih =>
    rw [children,List.flatMap_cons,List.length_append,←children,List.length_cons]
    have := (show ∀d,(birth d).length≤5 by decide) d
    omega

theorem Emits.bits (g : Emits (blank n) u (spent n) v) (l : k≤10*n+1) :
    (sweepWord (Energy.literal 1 u) k).length ≤ 512*(Energy.literal 1 u).length := by
  cases k with
  | zero =>
    change (Energy.literal 1 u).length≤_
    omega
  | succ k =>
    rw [sweepWord,stamp,produced,Fifo.exact,Energy.install]
    apply Nat.le_trans (childs _)
    have := g.highs (show k≤10*n by omega)
    rw [Energy.size]
    omega

theorem Emits.commands (g : Emits (blank n) u (spent n) v) (l : k≤10*n+2) :
    stamp (Energy.literal 1 u) k ≤ k*(512*(Energy.literal 1 u).length) := by
  induction k with
  | zero => rw [stamp,Nat.zero_mul];exact Nat.le_refl _
  | succ k ih =>
    rw [stamp,Nat.succ_mul]
    exact Nat.add_le_add (ih (by omega)) (g.bits (by omega))

theorem commandBound (last : Inst) (cs : List Inst) :
    stamp (sourceWord last cs) (10*cs.length+2) ≤
      (10*cs.length+2)*(512*(sourceWord last cs).length) :=
  (marked last cs).commands (Nat.le_refl _)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Query.Processor
