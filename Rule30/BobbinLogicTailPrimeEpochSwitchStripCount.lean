import Rule30.BobbinLogicTailPrimeEpochSwitchStripTiming

/-! An unbounded destructive count. The same 00 operation advances
one pair until the count reaches zero. A control bit rides the
incoming front through every decrement and selects the exit delay. -/
namespace Rule30.WriteChain.Strip

def zeros : Nat → Word → Word
  | 0,w => w
  | n+1,w => false::zeros n w

def front (w : Word) := raw false (false::w)

def tag (b : Bool) (v : Word) := true::true::false::b::v

def stock (n : Nat) (b : Bool) (v : Word) := zeros (4*n+2) (tag b v)

def grow (b : Bool) (v : Word) := raw false ((!b)::raw false (b::v))

def body (b : Bool) (v : Word) : Nat → Word
  | 0 => v
  | k+1 => grow b (body b v k)

theorem front_zero (n : Nat) (w : Word) : front (zeros n w)=zeros n (front w) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (List.cons false) ih

theorem front_tag (b : Bool) (v : Word) :
    front (tag b v)=tag (!b) (raw false (b::v)) := by
  cases b <;> rfl

theorem twice (w : Word) :
    evolve (zeros 6 w) 2=zeros 2 (front (front w)) := by rfl

theorem decrement (n : Nat) (b : Bool) (v : Word) :
    evolve (stock (n+1) b v) 2=stock n b (grow b v) := by
  have p : stock (n+1) b v=zeros 6 (zeros (4*n) (tag b v)) := by
    rw [stock,Nat.mul_succ]
    rfl
  rw [p,twice,front_zero,front_zero,front_tag,front_tag,Bool.not_not]
  rfl

theorem countdown (n : Nat) (b : Bool) (v : Word) {k : Nat} (l : k≤n) :
    evolve (stock n b v) (2*k)=stock (n-k) b (body b v k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,add,ih (by omega),show n-k=n-(k+1)+1 by omega,decrement,body]

theorem active (n : Nat) (b : Bool) (v : Word) :
    normal (stock n b v) ∧ Ready (stock n b v) := ⟨rfl,rfl,rfl⟩

theorem positive (n : Nat) (b : Bool) (v : Word) : Pair (stock (n+1) b v) false false := by
  rw [stock,Nat.mul_succ]
  exact ⟨⟨rfl,rfl⟩,rfl,rfl⟩

theorem empty (b : Bool) (v : Word) :
    Pair (stock 0 b v) true true ∧ Next (stock 0 b v)=b := by
  cases b <;> exact ⟨⟨⟨rfl,rfl⟩,rfl,rfl⟩,rfl⟩

theorem zeroTest (n : Nat) (b : Bool) (v : Word) {k : Nat} (l : k≤n) :
    let w := evolve (stock n b v) (2*k)
    Ready w ∧ (Test w=true ↔ k=n) ∧
    Delay w (if k=n then if b then 8 else 4 else 2) := by
  dsimp only
  rw [countdown n b v l]
  refine ⟨(active _ _ _).2,?_⟩
  by_cases p : k=n
  · rw [if_pos p,show n-k=0 by omega]
    obtain ⟨a,e⟩ := empty b (body b v k)
    have d := a.branch
    rw [e] at d
    exact ⟨⟨fun _ => p,fun _ => by rw [Test,a.2.1];rfl⟩,d⟩
  rw [if_neg p,show n-k=n-k-1+1 by omega]
  have h := positive (n-k-1) b (body b v k)
  exact ⟨⟨fun a => by rw [Test,h.2.1,h.2.2] at a;contradiction,
    fun a => False.elim (p a)⟩,h.delay2⟩

end Rule30.WriteChain.Strip
