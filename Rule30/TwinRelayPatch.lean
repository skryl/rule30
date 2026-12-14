import Rule30.TwinRelayGate

/-!
A finite initial patch can choose the state at any one stage. The
whole sampled window at that stage changes only at the chosen command.
There is no bound on the number of subsequent stages. Unlike a direct
diagnostic at the sampled tick, this theorem compares two ordinary
orbits initialized at tick zero.
-/
namespace Rule30.Twin.Loop
open RingScan

def seedAt (p : Script) (v : Bool) (k : Nat) (b : Bool) :=
  steps (replace (stage p v k) (address k) (!b)) (3*k)

def chosen (p : Script) (k : Nat) (b : Bool) : Nat → Bool
  | 0 => b
  | n+1 => (p (k+n)).act (chosen p k b n)

variable (p : Script) (v : Bool) (k : Nat) (b : Bool)

theorem bounded (i : Nat) (off : i<address k ∨ address k+6*k<i) :
    seedAt p v k b i=input p v i := by
  have a : steps (stage p v k) (3*k)=input p v := cancel _ _
  conv => rhs;rw [← a]
  exact local_steps _ _ (fun _ _ _ => if_neg (by omega))

theorem retains (i t : Nat) (h : i<address k) :
    atTime (seedAt p v k b) t i=atTime (input p v) t i := by
  rw [run_eq,run_eq]
  exact local_steps _ _ (fun _ _ _ => bounded _ _ _ _ _ (.inl (by omega)))

theorem localized (i : Nat) (h : i<span (3*k)) :
    atTime (seedAt p v k b) (tick k) i=
      replace (view p v k) (address k) (!b) i := by
  rw [tick,clock_read _ _ _ h,seedAt,reverse_cancel,replace,replace,seen _ _ _ _ h]

theorem continuation (n : Nat) :
    Entry (passes (seedAt p v k b) (3*(k+n))) (address (k+n))
      (chosen p k b n) (stream (shift p (k+n))) := by
  induction n with
  | zero =>
    rw [Nat.add_zero,seedAt,reverse_cancel]
    exact (invariant p v k).replace b
  | succ n ih =>
    rw [shifted] at ih
    rw [← Nat.add_assoc,step_at,chosen,Nat.mul_succ,passes_add]
    exact ih.transfer

theorem future (n : Nat) :
    let x := seedAt p v k b
    let j := k+n
    atTime x (tick j) (address j)=(!chosen p k b n) ∧
    atTime x (tick (j+1)) (address j+45)=chosen p k b (n+1) ∧
    (∀ i<42,atTime x (tick j) (address j+4+i)=(p j).bits i) := by
  have a := continuation p v k b n
  rw [shifted] at a
  have f := room (k+n)
  have g := room (k+n+1)
  rw [step_at] at g
  dsimp only
  rw [tick,tick,clock_read _ _ _ (by omega),clock_read _ _ _ (by omega),
    Nat.mul_succ,passes_add]
  refine ⟨a.bit,a.after.2.1,?_⟩
  intro i h
  rw [clock_read _ _ _ (by omega)]
  exact a.payload i h

theorem common_unread (u : Bool) (i : Nat) (a : address k<i) (h : i<span (3*k)) :
    view p v k i=view p u k i := by
  rw [seen _ _ _ _ h,seen _ _ _ _ h]
  by_cases t : i<address k+4
  · obtain ⟨r,l⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt a)
    rw [l,(invariant p v k).signal _ (by omega),(invariant p u k).signal _ (by omega)]
    have b : r=1 ∨ r=2 ∨ r=3 := by omega
    rcases b with rfl|rfl|rfl <;> rfl
  rw [show i=address k+4+(i-(address k+4)) by omega,
    (invariant p v k).read,(invariant p u k).read]

end Rule30.Twin.Loop
