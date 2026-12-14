import Rule30.TappedSync

/-!
An arbitrary repeated prefix with continuing higher memory. The round
length is fixed by its width. Repeated starts are equally spaced and
do not wait for a particular outcome. The next selectors and waits
form a triangular counter of unbounded precision.
-/
namespace Rule30.Ruler.Tapped.Flow

theorem endpoint (j : Nat) : 3*tick j+23*384=23*period j := by
  induction j with
  | zero => simp [tick,freq]
  | succ j ih => rw [tick,doubling];omega

theorem deadline (j : Nat) : tick j<8*period j := by
  have h := endpoint j
  omega

theorem phase_step (k j m : Nat) :
    frame (phase k) (period j*m)=phase (k+4^j*m) := by
  simp [phase,← add,freq,Nat.mul_add,Nat.mul_assoc]

theorem config_step (k j m : Nat) :
    (fixed (phase (k+4^j*m)) j).setting=(fixed (phase k) j).setting := by
  rw [shift_fixed,fixed_eq]
  rfl

theorem repeated (k n m : Nat) {j : Nat} (h : j<n) :
    fixed (phase (k+4^n*m)) j=fixed (phase k) j := by
  obtain ⟨a,e⟩ := Nat.pow_dvd_pow 4 h
  rw [e,Nat.pow_succ,Nat.mul_assoc,Nat.mul_assoc,fixed,fixed,phase,phase,
    ← add,← add,Nat.mul_add,Nat.add_right_comm _ _ (tick j),← Nat.mul_assoc 384 (4^j),
    ← freq,same_command]

theorem replay {k n : Nat} (s : OnTime (phase k) n) (m : Nat) :
    let x := frame (phase k) (period n*m)
    OnTime x n ∧ arrival x n=tick n ∧
      ∀ j<n, issue x j=issue (phase k) j ∧ arrival x j=tick j := by
  rw [phase_step]
  have r : OnTime (phase (k+4^n*m)) n := by
    intro j lt
    rw [repeated k n m lt];exact s j lt
  refine ⟨r,synchronized r (Nat.le_refl _),?_⟩
  intro j lt
  have le := Nat.le_of_lt lt
  rw [run_fixed r le,run_fixed s le,repeated k n m lt]
  exact ⟨rfl,synchronized r le⟩

/-- The outputs after leaving the repeated prefix, indexed by round
number m and bit position i. The factor 35 leaves time for the first new write after
each copy of the prefix before the next round. -/
def round (x : Row) (n m : Nat) := frame x (period n*(35*m))
def continuation (x : Row) (n m i : Nat) := outputs (round x n m) (2*n+i)

theorem offset (k n m i : Nat) :
    let s := k+4^n*(35*m)
    let b := 2*n+i
    k+4^n*(35*(m+2^i))=s+2^b+2^(b+1)*17 := by
  dsimp only
  rw [Nat.mul_add,Nat.mul_add,Nat.add_assoc]
  rw [Nat.pow_succ,Nat.pow_add,Nat.pow_mul]
  rw [Nat.mul_comm 35 (2^i),← Nat.mul_assoc _ (2^i) 35,show 2^2=4 by decide]
  omega

theorem rolling (k n : Nat) : Digital (continuation (phase k) n) := by
  intro i m
  let s := k+4^n*(35*m)
  let b := 2*n+i
  unfold continuation round
  rw [phase_step,phase_step,offset]
  have lt := Nat.lt_succ_self b
  exact (decisions.stable lt (s+2^b) 17).trans (decisions b s)

theorem recurrence (k n : Nat) (w : List Bool) :
    ∃ m<2^w.length, ∀ d, ∀ i, (lt : i<w.length) →
      continuation (phase k) n (m+2^w.length*d) i=w[i] := by
  let f := continuation (phase k) n
  refine ⟨dial f w w.length,small _ _ _,?_⟩
  intro d i lt
  rw [(rolling k n).stable lt]
  have v := (rolling k n).reads w w.length i lt
  simpa only [f,bit,List.getElem?_eq_getElem lt,Option.getD_some] using v

theorem distinct (k n m r b : Nat) :
    (∀ i<b, continuation (phase k) n m i=continuation (phase k) n r i) ↔
      m%2^b=r%2^b := (rolling k n).prefix_mod m r b

theorem next (k n m : Nat) :
    (issue (round (phase k) n (m+1)) n).active=
      !(issue (round (phase k) n m) n).active := by
  have a := rolling k n 0 m
  simpa only [continuation,Nat.pow_zero,Nat.add_zero,act] using a

/-- Each prefix bit executes on every round. The next selector uses
the new value at the shared address at exactly the fixed boundary. -/
theorem autonomous (w : List Bool) (m : Nat) :
    let n := w.length
    let x := round (program w) n m
    arrival x n=tick n ∧
    (∀ j, (lt : j<n) → arrival x j=tick j ∧ (issue x j).active=w[j]) ∧
    (issue x n).active=(frame x (tick n) (address n)) ∧
    (issue (round (program w) n (m+1)) n).active= !(issue x n).active := by
  have a := replay (on_time select_sync w) (35*m)
  refine ⟨a.2.1,?_,?_,next _ _ _⟩
  · intro j lt
    exact ⟨(a.2.2 j lt).2,(congrArg Decision.active (a.2.2 j lt).1).trans (runs w lt).1⟩
  let x := round (program w) w.length m
  have h : arrival x w.length=tick w.length := a.2.1
  have eq := (first_control (state x w.length) w.length).1
  change (issue x w.length).active=
    (state x w.length (address w.length)) at eq
  exact eq.trans (by rw [state,h])

theorem disjoint {n k : Nat} (h : OnTime (phase k) n) (m : Nat) :
    arrival (round (phase k) n m) (n+1)<period n*35 := by
  let x := round (phase k) n m
  have a : arrival x n=tick n := (replay h (35*m)).2.1
  have b : (issue x n).cost≤25 := by
    rw [show x=phase (k+4^n*(35*m)) by rw [←phase_step];rfl]
    exact (progresses _ _).2.2
  have c := Nat.mul_le_mul_left (period n) b
  have d := deadline n
  change arrival x n+period n*(issue x n).cost<period n*35
  omega

end Rule30.Ruler.Tapped.Flow
