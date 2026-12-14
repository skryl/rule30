import Rule30.RecurrentParallel

/-!
One change at a computed selector. At every subsequent active
address its effect is exactly the Boolean derivative of the sequence
of commands between the two addresses. The archived instructions
remain present and the unread control tape remains intact.
-/
namespace Rule30.Recurrent.Line

def Waiting (d : Schedule) (qs : List Instruction) (n : Nat) (x : Row) (g : Bool) :=
  At x (compile d n (stream qs n)) (signal g)

def checkedStep (x : Row) (d : Schedule) (n : Nat) (e : Bool) : Row :=
  fun i => run (Far.emit x e) (13*duration d n-4) (i-6*(duration d n:Int))

def follows (q : Instruction) := q.1 ^^ q.2

def change (qs : List Instruction) (i : Nat) : Nat → Bool
  | 0 => follows (letter qs i)
  | k+1 => change qs i k && follows (letter qs (i+k+1))

def delay (d : Schedule) (i : Nat) : Nat → Nat
  | 0 => duration d i
  | k+1 => delay d i k + duration d (i+k+1)

/-- The comparison issues just one pulse at address i. Later
addresses receive the result by ordinary uninterrupted evolution. -/
def following (x : Row) (d : Schedule) (i k : Nat) : Row :=
  fun j => run (Far.emit x true) (13*delay d i k-4) (j-6*(delay d i k:Int))

theorem derivative (q : Instruction) (g e : Bool) :
    choose q (g ^^ e) = (choose q g ^^ (e && follows q)) := by
  obtain ⟨a,b⟩ := q
  decide +revert +kernel

variable {d : Schedule} {qs : List Instruction} {i : Nat} {x : Row} {g : Bool}

theorem Waiting.test (r : Waiting d qs i x g) (e : Bool) :
    Waiting d qs (i+1) (checkedStep x d i e) (choose (letter qs i) (g ^^ e)) := by
  have s : Setup x (clock (8*d i) (compile d (i+1) (stream qs i).tail))
      (letter qs i) g := ⟨r.base.trans (peel _ _ _),r.data⟩
  have p := skip (s.write e)
  have eq : frame (fun j => run (Far.emit x e) 516 (j-240)) (8*d i) = checkedStep x d i e := by
    funext j
    unfold frame checkedStep duration
    rw [translate,← run_add]
    congr 1 <;> omega
  rw [eq] at p
  exact p

theorem Waiting.next (r : Waiting d qs i x g) :
    Waiting d qs (i+1) (frame x (duration d i)) (choose (letter qs i) g) := by
  have p := r.test false
  have eq : checkedStep x d i false = frame x (duration d i) := by
    funext j
    change run (run x 4) _ _ = _
    rw [← run_add,frame]
    congr 1
    unfold duration
    omega
  rwa [eq,Bool.xor_false] at p

theorem later_step (x : Row) (d : Schedule) (i k : Nat) :
    following x d i (k+1) = frame (following x d i k) (duration d (i+k+1)) := by
  have large : 40 ≤ delay d i k := by
    induction k with
    | zero => rw [delay,duration];omega
    | succ k ih => rw [delay];omega
  funext j
  unfold following frame
  rw [translate,← run_add,delay]
  congr 1 <;> omega

theorem propagation (d : Schedule) (qs : List Instruction) (a b : Bool) (i k : Nat) :
    Waiting d qs (i+k+1) (following (stage d qs a b i) d i k)
      (result a b qs (i+k+1) ^^ change qs i k) := by
  induction k with
  | zero =>
    have r : Waiting d qs i (stage d qs a b i) (result a b qs i) := running _ _ _ _ _
    have q := r.test true
    rw [derivative,Bool.true_and] at q
    exact q
  | succ k ih =>
    rw [later_step]
    have p := ih.next
    rw [derivative] at p
    exact p

/-- These are physical gate outputs at the same later address in
two copies of the same row. All commands to its left agree. -/
theorem causal (d : Schedule) (qs : List Instruction) (a b : Bool) (i k : Nat) :
    let x := following (stage d qs a b i) d i k
    let y := stage d qs a b (i+k+1)
    Routing.Op.LeftEq x y ∧
    gate x 0 = (gate y 0 ^^ change qs i k) := by
  have r := propagation d qs a b i k
  have z := running d qs a b (i+k+1)
  dsimp only
  refine ⟨r.base.trans z.base.symm,?_⟩
  rw [z.output.2]
  exact (At.output r).2

/-- For a stream of copy and invert instructions every later gate
changes, including all gates after the program runs out. -/
theorem persistent (d : Schedule) (qs : List Instruction) (a b : Bool)
    (transparent : ∀ n, follows (letter qs n) = true) (i k : Nat) :
    gate (following (stage d qs a b i) d i k) 0 = !(gate (stage d qs a b (i+k+1)) 0) := by
  have p : change qs i k = true := by
    induction k with
    | zero => rw [change,transparent]
    | succ k ih => rw [change,ih,transparent];rfl
  rw [(causal d qs a b i k).2,p,Bool.xor_true]

end Rule30.Recurrent.Line
