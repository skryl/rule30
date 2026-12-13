import Rule30.Plan.Packed

/-! Construct batches of inputs and prove their bit ordering. -/
namespace Rule30.Plan.Packed

variable {L d i j k n : Nat}

def constant (L : Nat) (a : Bool) := if a then ones L else 0

theorem constant_bit (hj : j < L) (a : Bool) : (constant L a).testBit j = a := by
  cases a <;> simp [constant, hj]

/-- The kth binary digit of every index j below 2^d. -/
def variableMask (k : Nat) : Nat → Nat
  | 0 => 0
  | d+1 =>
    if k = d then join 1 (2^d) 0 (ones (2^d))
    else join 1 (2^d) (variableMask k d) (variableMask k d)

theorem variable_bit (hj : j < 2^d) (hk : k < d) :
    (variableMask k d).testBit j = j.testBit k := by
  induction d generalizing j with
  | zero => omega
  | succ d ih =>
    rw [Nat.pow_succ] at hj
    rw [variableMask]
    rw [show ∀ v : Nat, v.testBit j = bit 1 v j 0 by simp [bit]]
    by_cases small : j < 2^d
    · split
      · next eq =>
        subst k
        rw [join_left (by decide) small, Nat.testBit_lt_two_pow small]
        simp [bit]
      · rw [join_left (by decide) small]
        simpa [bit] using ih small (by omega)
    · have upper : j-2^d < 2^d := by omega
      have hjk : j.testBit k =
          if k < d then (j-2^d).testBit k else (1:Nat).testBit (k-d) := by
        have h := Nat.testBit_two_pow_mul_add 1 upper k
        rwa [show 2^d*1+(j-2^d) = j by omega] at h
      rw [hjk]
      split
      · next eq =>
        subst k
        rw [join_right (by omega)]
        simp [bit, upper]
      · rw [join_right (by omega), if_pos (by omega)]
        simpa [bit] using ih upper (by omega)

def strip (L : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => join L n (strip L f n) (f n)

theorem strip_bit (f : Nat → Nat) (hj : j < L) (hi : i < n) :
    bit L (strip L f n) i j = (f i).testBit j := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [strip]
    by_cases lt : i < n
    · rw [join_left hj lt, ih lt]
    · have eq : i = n := by omega
      subst i
      rw [join_right (by omega)]
      simp [bit]

def tile (L n w : Nat) : Nat → Nat
  | 0 => w
  | d+1 => join L (n*2^d) (tile L n w d) (tile L n w d)

theorem tile_bit (w : Nat) (hj : j < L) (hi : i < n*2^d) :
    bit L (tile L n w d) i j = bit L w (i%n) j := by
  induction d generalizing i with
  | zero => simp only [Nat.pow_zero, Nat.mul_one] at hi; rw [tile, Nat.mod_eq_of_lt hi]
  | succ d ih =>
    rw [Nat.pow_succ, ← Nat.mul_assoc] at hi
    rw [tile]
    by_cases small : i < n*2^d
    · rw [join_left hj small, ih small]
    · rw [join_right (by omega), ih (by omega)]
      rw [← Nat.add_mul_mod_self_left (i-n*2^d) n (2^d), Nat.sub_add_cancel (by omega)]

def batch (L p l b : Nat) (header first zero : Nat → Nat) :=
  let left := strip L (fun i => constant L (l.testBit ((511-i)%p))) p
  join L 512 (tile L p left 9)
    (join L 5 (strip L header 5) (join L b (strip L first b)
      (join L 512 (tile L b (strip L zero b) 9) 0)))

/-- The two rows will use the zero block or the one block first.
Beyond the displayed prefix all cells are unrestricted. -/
structure Front (p l b h f z : Nat) (x : Row) : Prop where
  left : ∀ i : Nat, i < 512 → x (i-512) = l.testBit ((511-i)%p)
  header : ∀ i : Nat, i < 5 → x i = h.testBit i
  first : ∀ i : Nat, i < b → x (5+i) = f.testBit i
  zeros : ∀ i : Nat, i < 512 → x (5+b+i) = z.testBit (i%b)

theorem batch_tracks {x : Row} {p l b h f z : Nat} {a c e : Nat → Nat}
    (per : p = 3 ∨ p = 4) (pos : 0 < b) (hj : j < L) (input : Front p l b h f z x)
    (head : ∀ k < 5, (a k).testBit j = h.testBit k)
    (first : ∀ k < b, (c k).testBit j = f.testBit k)
    (zero : ∀ k < b, (e k).testBit j = z.testBit k) :
    Tracks L (batch L p l b a c e) j 512 x := by
  have hp : p > 0 := by omega
  intro i hi
  unfold batch
  by_cases left : i < 512
  · rw [join_left hj left, tile_bit _ hj (by simp; omega), strip_bit _ hj (Nat.mod_lt _ hp),
      constant_bit hj, show (↑(512:Nat) : Int) = 512 by decide, input.left i left]
    congr 1
    rcases per with rfl | rfl <;> omega
  rw [join_right (by omega)]
  by_cases mid : i-512 < 5
  · rw [join_left hj mid, strip_bit _ hj mid, head _ mid, ← input.header _ mid]
    congr 1
    omega
  rw [join_right (by omega)]
  by_cases init : i-512-5 < b
  · rw [join_left hj init, strip_bit _ hj init, first _ init, ← input.first _ init]
    congr 1
    omega
  have rest : i-512-5-b < 512 := by omega
  rw [join_right (by omega), join_left hj rest, tile_bit _ hj (by simp; omega), strip_bit _ hj (Nat.mod_lt _ pos),
    zero _ (Nat.mod_lt _ pos), ← input.zeros _ rest]
  congr 1
  omega

/-- Lane 32*z+h holds header h followed by arbitrarily many z blocks. -/
def uncovered (p l b : Nat) :=
  let L := 2^(b+5)
  let a := fun k => variableMask k (b+5)
  let s := fun k => variableMask (5+k) (b+5)
  let r := batch L p l b a s s
  ones L ^^^ coverage L r r

/-- Fix h and z. Lane o tests one o block followed by z blocks,
together with the original input. The case o = z is inadmissible. -/
def retry (p l b h z : Nat) :=
  let L := 2^b
  let a := fun k => constant L (h.testBit k)
  let s := fun k => constant L (z.testBit k)
  let r := batch L p l b a s s
  let v := batch L p l b a (fun k => variableMask k b) s
  (coverage L r v ||| (1 <<< z)) == ones L

/-- Find a candidate lane by bisection. Soundness is independent
of this heuristic since every unvisited lane stays in the mask. -/
def top (m : Nat) : Nat → Nat
  | 0 => 0
  | k+1 =>
    let d := 1 <<< k
    let upper := m >>> d
    if upper == 0 then top m k else d + top upper k

/-- Visit only set bits. Exhausted fuel with a nonempty mask fails. -/
def revisit (p l b m : Nat) : Nat → Bool
  | 0 => m == 0
  | n+1 => if m == 0 then true else
    let i := top m (b+5)
    retry p l b (i%32) (i/32) && revisit p l b (m ^^^ (1 <<< i)) n

def check (p l b : Nat) := revisit p l b (uncovered p l b) 4

end Rule30.Plan.Packed
