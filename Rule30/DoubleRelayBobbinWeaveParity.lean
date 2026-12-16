import Rule30.DoubleRelayBobbinWeaveCompiler

/-! Elementary parity calculus for the generated-control example.
A bit sequence is quiet to order n if its nth running XOR has
finite support. This is multiplicity at one for the polynomial of
a finite binary word, expressed without a polynomial library. -/
namespace Rule30.DoubleRelay.Bobbin.Weave.Prefix
set_option Elab.async false

abbrev Ray := Nat → Bool
def add (x y : Ray) : Ray := fun i => x i ^^ y i
def delay (x : Ray) : Ray
  | 0 => false
  | i+1 => x i

def sum (x : Ray) : Ray
  | 0 => x 0
  | i+1 => sum x i ^^ x (i+1)

def Vanish (x : Ray) (n : Nat) := ∀j,n≤j → x j=false
def Quiet : Nat → Ray → Prop
  | 0, x => ∃n,Vanish x n
  | k+1, x => Quiet k (sum x)

variable {x y : Ray} {k n : Nat}

theorem diff (x : Ray) (i : Nat) : x (i+1)=(sum x i ^^ sum x (i+1)) := by
  rw [sum]
  simp

theorem smaller (a : Quiet (k+1) x) : Quiet k x := by
  induction k generalizing x with
  | zero =>
    rw [Quiet,Quiet] at a
    obtain ⟨d,h⟩ := a
    refine ⟨d+1,?_⟩
    rintro (_|j) u
    · omega
    rw [diff x j,h j (by omega),h (j+1) (by omega)]
    rfl
  | succ k ih => exact ih (x:=sum x) a

theorem finite (a : Quiet k x) : ∃n,Vanish x n := by
  induction k with
  | zero => exact a
  | succ k ih => exact ih (smaller a)

theorem sum_add (x y : Ray) : sum (add x y)=add (sum x) (sum y) := by
  funext i
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [sum,ih]
    simp only [add,sum]
    exact (by decide : ∀a b c d : Bool,((a ^^ b) ^^ (c ^^ d))=((a ^^ c) ^^ (b ^^ d))) _ _ _ _

theorem sum_delay (x : Ray) : sum (delay x)=delay (sum x) := by
  funext i
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [sum,ih]
    cases i with
    | zero => simp [delay,sum]
    | succ i => rfl

theorem Quiet.added (a : Quiet k x) (b : Quiet k y) : Quiet k (add x y) := by
  induction k generalizing x y with
  | zero =>
    obtain ⟨u,a⟩ := a
    obtain ⟨v,b⟩ := b
    exact ⟨u+v,fun j l => by rw [add,a j (by omega),b j (by omega)];rfl⟩
  | succ k ih =>
    rw [Quiet,sum_add]
    exact ih a b

theorem Quiet.delayed (a : Quiet k x) : Quiet k (delay x) := by
  induction k generalizing x with
  | zero =>
    obtain ⟨u,a⟩ := a
    refine ⟨u+1,?_⟩
    rintro (_|j) l
    · rfl
    exact a j (by omega)
  | succ k ih =>
    rw [Quiet,sum_delay]
    exact ih a

theorem Quiet.cancel (a : Quiet k y) : Quiet k (add x y) ↔ Quiet k x := by
  refine ⟨fun b => ?_,fun b => b.added a⟩
  have c := b.added a
  rwa [show add (add x y) y=x by funext j;simp [add]] at c

theorem vanish_sum (a : Vanish x (n+1)) (b : Quiet k (sum x)) : Vanish (sum x) n := by
  obtain ⟨d,b⟩ := finite b
  intro j l
  have z (m : Nat) : sum x (j+m)=sum x j := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [←Nat.add_assoc,sum,a _ (by omega),ih]
      simp
  rw [←z d,b _ (by omega)]

theorem determined (a : Vanish x n) (b : Quiet n x) : ∀j,x j=false := by
  induction n generalizing x with
  | zero => exact fun j => a j (Nat.zero_le _)
  | succ n ih =>
    rw [Quiet] at b
    have h := ih (vanish_sum a b) b
    intro j
    cases j with
    | zero => exact h 0
    | succ j => rw [diff x j,h,h];rfl

end Rule30.DoubleRelay.Bobbin.Weave.Prefix
