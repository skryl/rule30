import Rule30.CouplerStripeAbacusRegister

/-! Decode the input and output fields. Only the width and
the position of the collision in the row are needed to read the
result. The decoder has no access to either operand or any date. -/
namespace Rule30.WriteChain.Abacus
open Strip Halo
open Rule30.Coupler
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def unpack (n s : Nat) (f : Nat → Bool) :=
  Counter.dial s (List.ofFn fun k : Fin (width n) => f k.val) (width n)
def input (x : Row) (n : Nat) (o : Int) :=
  unpack n (epoch n) (fun k => x (o+↑(Counter.tap k)))
def output (x : Row) (n i : Nat) :=
  unpack n (reference n (tag x i)) (sample x i n)
def modulus (n : Nat) := 2^(width n)

private theorem fullCycle (n s : Nat) (hs : Counter.start (width n)≤s) :
    Clock.Returns Counter.one (↑(Counter.tap (n+2))) s (modulus n) := by
  rw [modulus,width,Nat.pow_succ,Nat.mul_two]
  exact (Counter.clock (n+2)).cycle.later hs

theorem unpack.phase {n s v : Nat} {f : Nat → Bool} (hs : Counter.start (width n)≤s)
    (h : ∀k<width n,f k=Counter.read (s+v) (Counter.tap k)) :
    unpack n s f=v%modulus n := by
  have c := (fullCycle n (s+v%modulus n) (by omega)).times (v/modulus n)
  have m : 0<modulus n := Nat.pow_pos (by decide)
  symm
  apply Counter.dial_unique _ _ _ hs _ (Nat.mod_lt _ m)
  intro k l
  have q := c (Counter.tap k) (by have := embedded l;omega)
  rw [Nat.add_assoc,Nat.mod_add_div,←Counter.read_eq,←Counter.read_eq] at q
  unfold modulus at q
  rw [←q,←h k l]
  rw [List.getElem?_eq_getElem (by rwa [List.length_ofFn]),List.getElem_ofFn]
  rfl

variable {x : Row} {n a b : Nat}

theorem Loaded.input (h : Loaded x n a b) :
    input x n (origin b)=a%modulus n := by
  apply unpack.phase (bounds n).2.2
  intro k l
  have q := embedded l
  rw [h.incoming _ (by unfold origin;omega) (by have := bounds n;omega),
    phase,Counter.read_eq]

theorem Loaded.sum (h : Loaded x n a b) :
    let r := octet (a+b)
    output (run x (b+finish r)) n (head b)=(a+b)%modulus n := by
  dsimp only [output]
  rw [h.tagged]
  exact unpack.phase (by unfold reference;have := bounds n;omega) h.samples

theorem Loaded.exact (h : Loaded x n a b) (l : a+b<modulus n) :
    let r := octet (a+b)
    output (run x (b+finish r)) n (head b)=a+b := by
  dsimp only
  rw [h.sum,Nat.mod_eq_of_lt l]

/-- The registers with equal low three bits still distinguish all
non-overflowing quotients at the same physical upper taps. -/
theorem separated {y : Row} {d : Nat} (h : Loaded x n a b) (g : Loaded y n d b)
    (u : a+b<modulus n) (v : d+b<modulus n) (q : octet (a+b)=octet (d+b))
    (p : (a+b)/8≠(d+b)/8) :
    let r := octet (a+b)
    ∃k,3≤k ∧ k<width n ∧
      remote (run x (b+finish r)) (head b) r k≠
      remote (run y (b+finish r)) (head b) r k := by
  let r := octet (a+b)
  let s := reference n r
  let f := sample (run x (b+finish r)) (head b) n
  dsimp only
  apply Classical.byContradiction
  intro bad
  have m : ∀k<width n,f k=Counter.read (s+(d+b)) (Counter.tap k) := by
    intro k l
    have c := g.samples k l
    dsimp only at c
    rw [←q] at c
    rw [←c]
    have j := g.tagged
    rw [←q] at j
    dsimp only [f,sample,r]
    rw [h.tagged,j]
    split
    · rfl
    exact Classical.byContradiction (fun e => bad ⟨k,by omega,l,e⟩)
  have t : Counter.start (width n)≤s := by dsimp [s,reference];have := bounds n;omega
  have e : (a+b)%modulus n=(d+b)%modulus n :=
    (unpack.phase t (f:=f) h.samples).symm.trans (unpack.phase t m)
  rw [Nat.mod_eq_of_lt u,Nat.mod_eq_of_lt v] at e
  exact p (congrArg (·/8) e)

end Rule30.WriteChain.Abacus
