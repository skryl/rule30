import Rule30.TwoQuotientScan

/-!
Both exits, with exact Minsky instruction counts. Y is zero on
return. A failed division restores X even when n < D.
-/
namespace Rule30.Two.Quotient
variable {Q : Type} {p : Program Q} {q : Q} {u : Order Q}

def Order.cost (u : Order Q) (n : Nat) :=
  let k := n/(u.d+1)
  let r := n%(u.d+1)
  n+k+1+r+(k*(u.rate (u.accept n)+2)+1)

theorem arithmetic (u : Order Q) (n : Nat) :
    (u.exit (u.accept n),n%(u.d+1)+(u.rate (u.accept n)+1)*(n/(u.d+1)))=u.eval n := by
  by_cases a : n%(u.d+1)=0
  · simp [Order.eval,Order.accept,Order.exit,Order.rate,a]
  simp [Order.eval,Order.accept,Order.exit,Order.rate,a,Nat.mod_add_div]

theorem exact_cost (u : Order Q) (n : Nat) :
    u.cost n=n+(u.eval n).2+2*(n/(u.d+1))+2 := by
  rw [← arithmetic]
  simp only [Order.cost]
  rw [Nat.mul_comm (u.rate _+1),Nat.mul_add (n/(u.d+1)) _ (2:Nat),
    Nat.mul_add (n/(u.d+1)) (u.rate (u.accept n)) (1:Nat),Nat.mul_one,Nat.mul_two]
  omega

theorem execute (h : p q=some u) (n : Nat) :
    Runs p (start (q,n)) (u.cost n) (start (u.eval n)) := by
  let k := n/(u.d+1)
  let r := n%(u.d+1)
  have a := (divide h n).then (empty h r k)
  have b := a.then (rewards p q (u.accept n) r 0 k)
  rw [Nat.zero_add] at b
  have g := b.then (refill h (u.accept n) r k)
  rw [← arithmetic]
  exact g

def cost (p : Program Q) (s : State Q) :=
  match p s.1 with
  | none => 1
  | some a => a.cost s.2

theorem positive (p : Program Q) (s : State Q) : 0<cost p s := by
  unfold cost
  split
  · decide
  exact Nat.zero_lt_succ _

theorem advance (p : Program Q) (s : State Q) :
    Runs p (start s) (cost p s) (start (next p s)) := by
  obtain ⟨q,n⟩ := s
  simp only [cost,next]
  cases h : p q with
  | none => exact Two.fixed ((stop p (q,n)).mpr h) _
  | some a => exact execute h _

def clock (p : Program Q) (s : State Q) : Nat → Nat
  | 0 => 0
  | n+1 => cost p s+clock p (next p s) n

theorem lower (p : Program Q) (s : State Q) (n : Nat) : n≤clock p s n := by
  induction n generalizing s with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have := positive p s
    have := ih (next p s)
    rw [clock];omega

theorem trajectory (p : Program Q) (s : State Q) (n : Nat) :
    Runs p (start s) (clock p s n) (start (iterateSource (next p) s n)) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => exact (advance p s).then (ih (next p s))

theorem equivalent (p : Program Q) (s : State Q) :
    Halts (next p) (done p) s ↔ Halts (step (code p)) (stopped (code p)) (start s) := by
  constructor
  · rintro ⟨n,h⟩
    have e := trajectory p s n
    unfold Runs at e
    exact ⟨clock p s n,by rw [e,stop]; exact h⟩
  rintro ⟨n,h⟩
  have a := trajectory p s n
  unfold Runs at a
  refine ⟨n,?_⟩
  rw [← stop,← a,show clock p s n=n+(clock p s n-n) by have := lower p s n;omega,
    compose,Two.fixed h]
  exact h

end Rule30.Two.Quotient
