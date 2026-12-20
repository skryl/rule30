import Rule30.BobbinLogicReturnUniformRun

/-!
At its first possible sweep, each extra base-five digit selects *all*
five actual cursor phases, affinely with a nonzero slope. The slope and
offset can depend on the flanks and the earlier digits.
-/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Uniform
open Action (act rep history shift)
open Branch (rank)
set_option Elab.async false

def delay (k : Nat) := 3*k/2

theorem before (k : Nat) : rank (delay k) = k := by unfold rank delay; omega

theorem after (k : Nat) : rank (delay k+1) = k+1 := by unfold rank delay; omega

theorem feedback (s : State) (j : Nat) :
    (turns s (j+1)).write = (turns s j).write + shift s.ones (history s j) := by
  induction j generalizing s with
  | zero => exact Action.translate _ _
  | succ j ih =>
    rw [history, Nat.add_comm (j+1) 1, turns.add, Nat.add_comm j 1, turns.add s 1 j,Nat.add_comm 1 j]
    exact ih (turn s)

variable {s w : Tape} {k : Nat}

theorem batch_shift (s : Tape) (h : act w s = s) (m : Nat) :
    shift (rep w m) s = phase m * shift w s := by
  induction m with
  | zero =>
    have z : Action.below [] s = [] := by
      clear h
      induction s with
      | nil => rfl
      | cons a s ih => exact ih
    rw [rep,shift,z]
    exact (show ∀ d : Digit, 0 = 0*d by decide) _
  | succ m ih =>
    rw [rep, Action.shift.product, h, ih, phase.add]
    exact (show ∀ a b : Digit, a + b*a = (b+1)*a by decide) _ _

theorem varies (w : Tape) (l : s.length = delay k) (m : Nat) :
    act (rep w (5^k*m)) s = s ∧ shift (rep w (5^k*m)) s = phase m * shift (rep w (5^k)) s := by
  have h := Branch.cancel w s
  rw [l,before] at h
  exact ⟨Branch.powerReturn h _, by rw [rep.mul]; exact batch_shift s h m⟩

theorem slope (w a b : Tape) (l : s.length = delay k) (m : Nat) :
    shift (a++rep w (5^k*m)++b) s =
      shift (a++b) s + phase m * shift (rep w (5^k)) (act a s) := by
  have z := varies w ((Action.length a s).trans l) m
  rw [Action.shift.product,Action.shift.product,Action.append,z.1,z.2,Action.shift.product]
  exact (show ∀ a b c : Digit, a+b+c = a+c+b by decide) _ _ _

theorem active (f : Full (delay k+1) w) (l : s.length = delay k) :
    shift (rep w (5^k)) s ≠ 0 := by
  intro e
  have z := Branch.cancel w s
  rw [l,before] at z
  have g : 5^rank (delay k+1) ∣ 5^k :=
    (f (s++[0]) (by simp [l]) _).mp (by rw [Action.last,z,e];rfl)
  rw [after,Nat.pow_succ] at g
  have u : 5 ∣ 1 := Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (a := 5) (n := k) (by decide))
    (by rw [Nat.mul_one];exact g)
  contradiction

theorem first (f : Full (delay k+1) w) (p : Digit) (a b : Tape) (x : Nat) :
    ∃ d : Digit, d ≠ 0 ∧ ∀ m,
      (∀ j, j ≤ delay k → probe p a w b (x+5^k*m) j = probe p a w b x j) ∧
      probe p a w b (x+5^k*m) (delay k+1) =
        probe p a w b x (delay k+1) + phase m * d := by
  let u := setup p a w b x
  let t := history u (delay k)
  have l : t.length = delay k := Block.history_size ..
  have h : Full (delay k) w := f.cut (by omega) (by
    rw [after,before,show delay k+1-delay k=1 by omega]; rfl)
  refine ⟨shift (rep w (5^k)) (act (a++rep w x) t),
    active f ((Action.length ..).trans l),fun m => ?_⟩
  have eq : agree (setup p a w b (x+5^k*m)) u (delay k) :=
    (h.compare p a b _ _).mpr (by rw [before,Nat.add_mul_mod_self_left])
  simp only [raw]
  refine ⟨eq,?_⟩
  have tr : history (setup p a w b (x+5^k*m)) (delay k) = t := by
    cases y : delay k with
    | zero => rw [show t = [] by unfold t;rw [y];rfl]; rfl
    | succ n =>
      rw [y] at eq
      have z : agree (setup p a w b (x+5^k*m)) u n := fun i d => eq i (by omega)
      unfold t; rw [y,z.trace]
  rw [feedback,feedback,eq _ (Nat.le_refl _),tr]
  change (turns u _).write + shift (a++rep w (x+5^k*m)++b) t =
    (turns u _).write + shift (a++rep w x++b) t + _
  rw [rep.add,←List.append_assoc a,slope w _ _ l]
  exact (show ∀ a b c : Digit,a+(b+c)=a+b+c by decide) _ _ _

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Uniform
