import Rule30.BobbinPopsSize

/-! A sufficiently long repetition forces the *whole* FIFO to repeat. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Pops
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 600000

variable {s : State} {f : Stream} {i j h k m n : Nat}

def head (s : State) (k : Nat) := (steps s k).ones.head?

def Repeats (s : State) (n h : Nat) :=
  (∀ j<h,head s j≠none) ∧ (∀ j,j+n<h → head s (j+n)=head s j)

def sample (s : State) (n : Nat) (j : Nat) : Digit := (head s (j%n)).getD 0

theorem sample.period (s : State) (n : Nat) : Period (sample s n) n := by
  intro j
  simp [sample,Nat.add_mod_right]

theorem Repeats.stream (g : Repeats s n h) (a : 0<n) :
    Streamed s (sample s n) h := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro l
    change head s j=_
    by_cases b : j<n
    · unfold sample
      rw [Nat.mod_eq_of_lt b]
      have u := g.1 j l
      cases e : head s j with
      | none => exact False.elim (u e)
      | some r => rfl
    have c := g.2 (j-n) (by omega)
    have d := (sample.period s n) (j-n)
    rw [Nat.sub_add_cancel (by omega)] at c d
    rw [c,d]
    exact ih _ (by omega) (by omega)

theorem Streamed.returned (g : Streamed s f (s.ones.length+3*n))
    (p : Period f n) (a : 0<n) : steps s n=s := by
  have u := g.short (k:=n) (by omega)
  have v := g.later (k:=n) (n:=s.ones.length) (by omega)
  rw [p.shift] at v
  have b := u.width
  rw [emitted.length,g.balanced p a] at b
  have c : (steps s n).ones.length=s.ones.length := by omega
  have e : (steps s n).ones=s.ones := by
    rw [←c] at v
    rw [v.initial,c]
    exact (g.short (k:=s.ones.length) (by omega)).initial.symm
  have d := drift.eq s f n
  rw [p.zero _ (g.overlap p a)] at d
  have z : (steps s n).write=s.write := by
    rw [u.account.1,←d]
    exact (show ∀ r : Digit,r+0=r by decide +kernel) _
  exact (show ∀ x y : State,x.write=y.write → x.ones=y.ones → x=y from
    fun ⟨_,_⟩ ⟨_,_⟩ hx hy => by simp_all only [State.mk.injEq]) _ _ z e

theorem Repeats.returned (g : Repeats s n (s.ones.length+3*n))
    (a : 0<n) : steps s n=s :=
  (g.stream a).returned (sample.period _ _) a

theorem periodicSteps (e : steps s n=s) (j : Nat) : steps s (j+n)=steps s j := by
  rw [Nat.add_comm,steps.add,e]

theorem repeats_iff (l : s.ones≠[]) (a : 0<n) :
    Repeats s n (s.ones.length+3*n) ↔ steps s n=s := by
  refine ⟨fun g => g.returned a, fun e => ⟨?_,?_⟩⟩
  · intro j _ h
    have empty : (steps s j).ones=[] := List.head?_eq_none_iff.mp h
    have idle (k : Nat) : steps s (j+k)=steps s j := by
      induction k with
      | zero => rfl
      | succ k ih => rw [Nat.add_succ,steps,ih,pop,empty]
    have ret (j : Nat) : steps s (j*n)=s := by
      induction j with
      | zero => rw [Nat.zero_mul,steps]
      | succ j ih => rw [Nat.succ_mul,periodicSteps e,ih]
    have d := idle (j*n-j)
    rw [Nat.add_sub_of_le (Nat.le_mul_of_pos_right j a),ret] at d
    apply l
    rw [d,empty]
  intro j _
  rw [head,head,periodicSteps e]

end Rule30.ForwardLoom.Bobbin.Fifo.Pops
