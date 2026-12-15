import Rule30.PrizeWindows
import Rule30.Locality

/-!
A power lower bound for activity near the fixed center.

In a length 2h interval, a high site either has company in the other
half or forces a high in the middle h sites after h/2 ticks. Summing
this inequality over translated intervals and halving h repeatedly
gives a lower bound on the number of high sites near any high apex.

The single-seed specialization uses the center window theorem to find
an apex. Its rectangle lies inside the forward cone of the seed and the
backward cone of a later center bit. This is a spacetime count. It does
not give the same power bound on an individual column or on the cost
of computing the apex bit.
-/

namespace Rule30.Prize.Cone

variable {x : Row} {a b j : Int} {d h n k : Nat}

/-- Occupancy of the half-open spatial interval [j,j+h). -/
def lit (x : Row) (j : Int) (h : Nat) : Nat :=
  if ∃ r < h, x (j+↑r) = true then 1 else 0

theorem lit_of (lo : j ≤ a) (hi : a < j+h) (on_ : x a = true) :
    lit x j h = 1 := by
  unfold lit
  apply if_pos
  exact ⟨(a-j).toNat,by omega,by rwa [show j+↑(a-j).toNat=a by omega]⟩

theorem lit_cases (x : Row) (j : Int) (h : Nat) :
    lit x j h = 0 ∨ lit x j h = 1 := by
  unfold lit
  split <;> simp

theorem dark (off : lit x j h = 0) (lo : j ≤ a) (hi : a < j+h) :
    x a = false := by
  cases e : x a with
  | false => rfl
  | true =>
    have bad := lit_of lo hi e
    omega

theorem witness (yes : lit x j h = 1) :
    ∃ a, j ≤ a ∧ a < j+h ∧ x a = true := by
  unfold lit at yes
  split at yes
  · rename_i hit
    obtain ⟨r,small,on_⟩ := hit
    exact ⟨j+r,by omega,by omega,on_⟩
  · contradiction

private theorem rightmost (yes : lit x j h = 1) :
    ∃ a, j ≤ a ∧ a < j+h ∧ x a = true ∧ ∀ z, a < z → z < j+h → x z = false := by
  induction h with
  | zero => obtain ⟨_,_,_,_⟩ := witness yes;omega
  | succ h ih =>
    cases e : x (j+h) with
    | true => exact ⟨j+h,by omega,by omega,e,by intros;omega⟩
    | false =>
      obtain ⟨p,lo,hi,on_⟩ := witness yes
      have ne : p ≠ j+h := by intro eq;rw [eq,e] at on_;contradiction
      obtain ⟨a,l,r,hit,last⟩ := ih (lit_of lo (by omega) on_)
      refine ⟨a,l,by omega,hit,?_⟩
      intro z left right
      by_cases eq : z=j+h
      · rwa [eq]
      exact last _ left (by omega)

private theorem leftmost (yes : lit x j h = 1) :
    ∃ a, j ≤ a ∧ a < j+h ∧ x a = true ∧ ∀ z, j ≤ z → z < a → x z = false := by
  induction h generalizing j with
  | zero => obtain ⟨_,_,_,_⟩ := witness yes;omega
  | succ h ih =>
    cases e : x j with
    | true => exact ⟨j,by omega,by omega,e,by intros;omega⟩
    | false =>
      obtain ⟨p,lo,hi,on_⟩ := witness yes
      have ne : p ≠ j := by intro eq;rw [eq,e] at on_;contradiction
      obtain ⟨a,l,r,hit,first⟩ := ih (j:=j+1) (lit_of (by omega) (by omega) on_)
      refine ⟨a,by omega,by omega,hit,?_⟩
      intro z left right
      by_cases eq : z=j
      · rwa [eq]
      exact first _ (by omega) right

/-- Neither advance assumes a blank half-line. Twice the travel distance
is enough clearance because outside disturbances have speed at most one. -/
private theorem travel_right (hit : x a = true)
    (off : ∀ z, a < z → z ≤ a+2*d → x z = false) : run x d (a+d) = true := by
  induction d generalizing x a with
  | zero => simpa [run]
  | succ d ih =>
    rw [show d+1=1+d by omega, run_add, show a+↑(1+d)=a+1+↑d by omega]
    apply ih
    · change step x (a+1) = true
      rw [step,localRule,Int.add_sub_cancel,hit,off _ (by omega) (by omega),
        off _ (by omega) (by omega)]
      rfl
    intro z lo hi
    change step x z = false
    rw [step,localRule,off _ (by omega) (by omega),off _ (by omega) (by omega),
      off _ (by omega) (by omega)]
    rfl

private theorem travel_left (hit : x a = true)
    (off : ∀ z, a-2*d ≤ z → z < a → x z = false) : run x d (a-d) = true := by
  induction d generalizing x a with
  | zero => simpa [run]
  | succ d ih =>
    rw [show d+1=1+d by omega,run_add,show a-↑(1+d)=a-1-↑d by omega]
    apply ih
    · change step x (a-1) = true
      rw [step,localRule,Int.sub_add_cancel,hit,off _ (by omega) (by omega),
        off _ (by omega) (by omega)]
      rfl
    intro z lo hi
    change step x z = false
    rw [step,localRule,off _ (by omega) (by omega),off _ (by omega) (by omega),
      off _ (by omega) (by omega)]
    rfl

/-- A high in a length-4d interval contributes to at least two of the
three half-length intervals indicated on the right. -/
theorem halve (x : Row) (j : Int) (d : Nat) :
    2*lit x j (4*d) ≤ lit x j (2*d) + lit x (j+2*d) (2*d) + lit (run x d) (j+d) (2*d) := by
  rcases lit_cases x j (4*d) with off | yes
  · omega
  obtain ⟨p,lo,hi,hit⟩ := witness yes
  rcases lit_cases x j (2*d) with left|left
  · have pm : j+2*d ≤ p := by
      by_cases near : p < j+2*d
      · rw [dark left lo (by omega)] at hit;contradiction
      omega
    have right := lit_of (h:=2*d) pm (by omega) hit
    obtain ⟨a,l,r,on_,first⟩ := leftmost right
    have arrive := travel_left (d:=d) on_ (by
      intro z low high
      by_cases side : z < j+2*d
      · exact dark left (by omega) (by omega)
      exact first _ (by omega) high)
    have mid := lit_of (j:=j+d) (h:=2*d) (by omega) (by omega) arrive
    omega
  rcases lit_cases x (j+2*d) (2*d) with right|right
  · obtain ⟨a,l,r,on_,last⟩ := rightmost left
    have arrive := travel_right (d:=d) on_ (by
      intro z low high
      by_cases side : z < j+2*d
      · exact last _ low (by omega)
      exact dark right (by omega) (by omega))
    have mid := lit_of (j:=j+d) (h:=2*d) (by omega) (by omega) arrive
    omega
  omega

def sum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => sum f n + f n

private theorem sum_add (f g : Nat → Nat) (n : Nat) :
    sum (fun t => f t + g t) n = sum f n + sum g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sum,ih];omega

private theorem sum_scale (f : Nat → Nat) (a n : Nat) :
    sum (fun t => a * f t) n = a * sum f n := by
  induction n with
  | zero => simp [sum]
  | succ n ih => rw [sum,ih,sum,Nat.mul_add]

private theorem sum_const (a n : Nat) : sum (fun _ => a) n = n*a := by
  induction n with
  | zero => simp [sum]
  | succ n ih => rw [sum,ih,Nat.succ_mul]

theorem sub_sum {f g : Nat → Nat} {m n r : Nat} (fit : r+m ≤ n)
    (le : ∀ t < m, f t ≤ g (r+t)) : sum f m ≤ sum g n := by
  have part (q : Nat) (small : q ≤ m) : sum f q ≤ sum g (r+q) := by
    induction q with
    | zero => exact Nat.zero_le _
    | succ q ih =>
      rw [← Nat.add_assoc,sum,sum]
      exact Nat.add_le_add (ih (by omega)) (le q (by omega))
  have grow (u : Nat) (lower : r+m ≤ u) : sum g (r+m) ≤ sum g u := by
    induction u with
    | zero => simp [show r+m=0 by omega]
    | succ u ih =>
      by_cases top : r+m=u+1
      · simp [top]
      have h := ih (by omega)
      rw [sum]
      omega
  exact Nat.le_trans (part m (by omega)) (grow n fit)

/-- Sum over u ticks from T and v consecutive sites from z. -/
def box (f : Nat → Int → Nat) (T : Nat) (z : Int) (u v : Nat) :=
  sum (fun t => sum (fun j => f (T+t) (z+j)) v) u

variable {T u v U V : Nat} {z : Int}

theorem box_add (f g : Nat → Int → Nat) (T : Nat) (z : Int) (u v : Nat) :
    box (fun t j => f t j + g t j) T z u v = box f T z u v + box g T z u v := by
  simp only [box,sum_add]

theorem box_scale (f : Nat → Int → Nat) (a T : Nat) (z : Int) (u v : Nat) :
    box (fun t j => a * f t j) T z u v = a * box f T z u v := by
  simp only [box,sum_scale]

theorem box_mono {f g : Nat → Int → Nat} (le : ∀ t j, f t j ≤ g t j) :
    box f T z u v ≤ box g T z u v := by
  apply sub_sum (r:=0) (by omega)
  intro t _
  apply sub_sum (r:=0) (by omega)
  intro j _
  simp only [Nat.zero_add]
  exact le _ _

/-- Bound the sum on a shifted box by a sum over a containing box. -/
theorem offset (f : Nat → Int → Nat) (s b : Nat) (time : s+u ≤ U) (width : b+v ≤ V) :
    box (fun t j => f (t+s) (j+b)) T z u v ≤ box f T z U V := by
  apply sub_sum time
  intro t _
  apply sub_sum width
  intro j _
  dsimp only
  rw [show T+t+s=T+(s+t) by omega,show z+↑j+↑b=z+↑(b+j) by omega]
  exact Nat.le_refl _

def occupancy (x : Row) (h t : Nat) (j : Int) := lit (run x t) j h

/-- An interval can shrink by a factor two while retaining at least
two thirds of the occupancy sum on a slightly larger box. -/
theorem scale (x : Row) (T : Nat) (z : Int) (u v d : Nat) :
    2 * box (occupancy x (4*d)) T z u v ≤
      3 * box (occupancy x (2*d)) T z (u+d) (v+2*d) := by
  let f := occupancy x (2*d)
  have h : box (fun t j => 2*occupancy x (4*d) t j) T z u v ≤
      box (fun t j => f t j + f (t+0) (j+↑(2*d)) + f (t+d) (j+d)) T z u v := by
    apply box_mono
    intro t j
    simpa only [f,occupancy,run_add,Nat.add_zero,Int.natCast_mul] using
      halve (run x t) j d
  rw [box_scale,box_add,box_add] at h
  have a := offset (T:=T) (z:=z) (u:=u) (v:=v) (U:=u+d) (V:=v+2*d)
    f 0 0 (by omega) (by omega)
  simp only [Nat.add_zero,Int.natCast_zero,Int.add_zero] at a
  change box f T z u v ≤ _ at a
  have b := offset (T:=T) (z:=z) (u:=u) (v:=v) (U:=u+d) (V:=v+2*d)
    f 0 (2*d) (by omega) (by omega)
  have c := offset (T:=T) (z:=z) (u:=u) (v:=v) (U:=u+d) (V:=v+2*d)
    f d d (by omega) (by omega)
  change _ ≤ 3*box f T z (u+d) (v+2*d)
  omega

/-- A single high site is one unit, regardless of its neighbors. -/
def high (x : Row) (t : Nat) (j : Int) := (run x t j).toNat

private theorem pairs (x : Row) (T : Nat) (z : Int) (u v : Nat) :
    box (occupancy x 2) T z u v ≤ 2*box (high x) T z u (v+1) := by
  have h : box (occupancy x 2) T z u v ≤
      box (fun t j => high x t j + high x (t+0) (j+↑(1:Nat))) T z u v := by
    apply box_mono
    intro t j
    unfold occupancy high
    rcases lit_cases (run x t) j 2 with no|yes
    · omega
    obtain ⟨a,l,r,hit⟩ := witness yes
    rcases show a=j ∨ a=j+↑(1:Nat) by omega with rfl|eq
    · rw [hit,Bool.toNat_true];omega
    · rw [eq] at hit
      rw [Nat.add_zero,hit,Bool.toNat_true];omega
  rw [box_add] at h
  have a := offset (T:=T) (z:=z) (u:=u) (v:=v) (U:=u) (V:=v+1)
    (high x) 0 0 (by omega) (by omega)
  simp only [Nat.add_zero,Int.natCast_zero,Int.add_zero] at a
  change box (high x) T z u v ≤ _ at a
  have b := offset (T:=T) (z:=z) (u:=u) (v:=v) (U:=u) (V:=v+1)
    (high x) 0 1 (by omega) (by omega)
  omega

/-- Iterating the three-way cover. The accumulated margins are at most
2^k ticks and 2·2^k sites. -/
theorem scales (x : Row) (T : Nat) (z : Int) (u v k : Nat) :
    2^k * box (occupancy x (2*2^k)) T z u v ≤
      3^k * (2 * box (high x) T z (u+2^k) (v+2*2^k)) := by
  induction k generalizing u v with
  | zero =>
    have h := pairs x T z u v
    have a := offset (T:=T) (z:=z) (u:=u) (v:=v+1) (U:=u+1) (V:=v+2)
      (high x) 0 0 (by omega) (by omega)
    simp only [Nat.add_zero,Int.natCast_zero,Int.add_zero] at a
    change box (high x) T z u (v+1) ≤ _ at a
    simp only [Nat.pow_zero,Nat.mul_one,Nat.one_mul]
    omega
  | succ k ih =>
    have first := Nat.mul_le_mul_left (2^k) (scale x T z u v (2^k))
    have more := ih (u+2^k) (v+2*2^k)
    rw [Nat.pow_succ,Nat.pow_succ,
      show 2*(2^k*2) = 4*2^k by omega,
      show u+2^k*2 = u+2^k+2^k by omega,
      show v+4*2^k = v+2*2^k+2*2^k by omega,
      Nat.mul_assoc (2^k),Nat.mul_right_comm (3^k) 3]
    apply Nat.le_trans first
    rw [Nat.mul_left_comm, Nat.mul_comm _ 3]
    exact Nat.mul_le_mul_left 3 more

variable {i : Int} {q : Nat}

/-- A high cell always has at least one high ancestor on every
preceding row of its light cone. -/
theorem ancestor (on_ : run x (T+q) i = true) (t : Nat) (le : t ≤ q) :
    ∃ a, i-↑q ≤ a ∧ a ≤ i+↑q ∧ run x (T+t) a = true := by
  apply Classical.byContradiction
  intro none
  have eq := light_cone (x:=run x (T+t)) (y:=fun _ => false) (t:=q-t) (i:=i) (by
    intro j lo hi
    cases h : run x (T+t) j with
    | false => rfl
    | true => exact False.elim (none ⟨j,by omega,by omega,h⟩))
  have blank (n : Nat) : run (fun _ => false) n = (fun _ => false) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [run,ih];rfl
  rw [← run_add,show T+t+(q-t)=T+q by omega,on_,blank] at eq
  contradiction

/-- Each high ancestor contributes to 2q consecutive starting positions
in the coarse occupancy sum. -/
theorem coarse (on_ : run x (T+q) i = true) :
    q*(2*q) ≤ box (occupancy x (2*q)) T (i-3*q+1) q (4*q) := by
  rw [← sum_const (2*q) q]
  apply sub_sum (r:=0) (by omega)
  intro t ht
  dsimp only
  rw [Nat.zero_add]
  obtain ⟨a,l,r,hit⟩ := ancestor on_ t (by omega)
  rw [show 2*q = sum (fun _ => 1) (2*q) by rw [sum_const,Nat.mul_one]]
  apply sub_sum (r:=(a-i+q).toNat) (by omega)
  intro j hj
  dsimp only [occupancy]
  rw [sum_const,Nat.mul_one,lit_of (by omega) (by omega) hit]
  exact Nat.le_refl _

/-- Every high apex at time T+q lies in a rectangle of 2q ticks by
6q sites containing at least (8/3)^k high cells, where q = 2^k.
The seed and the contents outside the rectangle are unrestricted. -/
theorem around_high (size : q = 2^k) (on_ : run x (T+q) i = true) :
    8^k ≤ 3^k * box (high x) T (i-3*q+1) (2*q) (6*q) := by
  have times := scales x T (i-3*q+1) q (4*q) k
  rw [← size,show q+q=2*q by omega,show 4*q+2*q=6*q by omega] at times
  have lower := Nat.le_trans (Nat.mul_le_mul_left q (coarse on_)) times
  have cube : 8^k = q*(q*q) := by
    rw [size,← Nat.mul_pow,← Nat.mul_pow]
  rw [Nat.mul_left_comm q 2, Nat.mul_left_comm q 2, ← cube, Nat.mul_left_comm (3^k) 2] at lower
  omega

def low (x : Row) (t : Nat) (j : Int) := (!run x t j).toNat

/-- Three sites, two on the current row and one on the next, always
contain a low. This gives a quadratic lower bound for the other color. -/
theorem lows (x : Row) (T : Nat) (z : Int) (u v : Nat) :
    (u-1)*(v-1) ≤ 3*box (low x) T z u v := by
  by_cases empty : u=0 ∨ v=0
  · rcases empty with rfl|rfl <;> simp
  let f := low x
  have h : box (fun _ _ => 1) T z (u-1) (v-1) ≤
      box (fun t j => f (t+0) (j+↑(0:Nat)) + f (t+0) (j+↑(1:Nat)) +
        f (t+1) (j+↑(1:Nat))) T z (u-1) (v-1) := by
    apply box_mono
    intro t j
    simp only [f,low,Nat.add_zero,Int.natCast_zero,Int.add_zero,Int.natCast_one,
      run,step,localRule,Int.add_sub_cancel]
    cases run x t j <;> cases run x t (j+1) <;> simp <;> omega
  rw [box_add,box_add] at h
  have ones : box (fun _ _ => 1) T z (u-1) (v-1) = (u-1)*(v-1) := by
    simp only [box,sum_const,Nat.mul_one]
  rw [ones] at h
  have a := offset (T:=T) (z:=z) (u:=u-1) (v:=v-1) (U:=u) (V:=v)
    f 0 0 (by omega) (by omega)
  have b := offset (T:=T) (z:=z) (u:=u-1) (v:=v-1) (U:=u) (V:=v)
    f 0 1 (by omega) (by omega)
  have c := offset (T:=T) (z:=z) (u:=u-1) (v:=v-1) (U:=u) (V:=v)
    f 1 1 (by omega) (by omega)
  change _ ≤ 3*box f T z u v
  omega

private def jump (b a c : Bool) := ((a == b) && (c != b)).toNat

/-- Counts a spatial 01 if b is false and a spatial 10 if b is true. -/
def pair (x : Row) (b : Bool) (t : Nat) (j : Int) :=
  jump b (run x t j) (run x t (j+1))

/-- A one at the next tick forces a nearby pair of the specified
orientation, either now or one tick later. -/
private theorem local_pair : ∀ v a b c d e : Bool,
    (if v then localRule a b c else localRule b c d).toNat ≤
      jump v a b + jump v b c + jump v c d +
      jump v (localRule a b c) (localRule b c d) +
      jump v (localRule b c d) (localRule c d e) := by decide +kernel

private theorem cover (x : Row) (b : Bool) (t : Nat) (j : Int) :
    high x (t+1) (j+2) ≤
      pair x b (t+0) (j+b.toNat) + pair x b (t+0) (j+↑(b.toNat+1)) +
      pair x b (t+0) (j+↑(b.toNat+2)) + pair x b (t+1) (j+↑(b.toNat+1)) +
      pair x b (t+1) (j+↑(b.toNat+2)) := by
  let p := j+b.toNat
  let y := run x t
  have one : step y (p+1) = localRule (y p) (y (p+1)) (y (p+2)) := by
    rw [step,Int.add_sub_cancel,show p+1+1=p+2 by omega]
  have two : step y (p+2) = localRule (y (p+1)) (y (p+2)) (y (p+3)) := by
    rw [step,show p+2-1=p+1 by omega,show p+2+1=p+3 by omega]
  have three : step y (p+3) = localRule (y (p+2)) (y (p+3)) (y (p+4)) := by
    rw [step,show p+3-1=p+2 by omega,show p+3+1=p+4 by omega]
  have atCenter : step y (j+2) = if b then step y (p+1) else step y (p+2) := by
    cases b <;> simp [p,show j+1+1=j+2 by omega]
  rw [show j+↑(b.toNat+1)=p+1 by unfold p;omega,
      show j+↑(b.toNat+2)=p+2 by unfold p;omega]
  change (step y (j+2)).toNat ≤ jump b (y p) (y (p+1)) + jump b (y (p+1)) (y (p+1+1)) +
    jump b (y (p+2)) (y (p+2+1)) + jump b (step y (p+1)) (step y (p+1+1)) +
    jump b (step y (p+2)) (step y (p+2+1))
  rw [show p+1+1=p+2 by omega,show p+2+1=p+3 by omega,atCenter,one,two,three]
  exact local_pair _ _ _ _ _ _

private theorem shift (f : Nat → Int → Nat) (T : Nat) (z : Int) (u v : Nat) : box f (T+1) (z+2) u v =
      box (fun t j => f (t+1) (j+2)) T z u v := by
    unfold box
    apply congrArg (fun g => sum g u)
    funext t
    apply congrArg (fun g => sum g v)
    funext j
    dsimp only
    rw [show T+1+t=T+t+1 by omega,show z+2+↑j=z+↑j+2 by omega]

/-- Both orientations inherit the high count, up to a factor five
and an extra row and three extra starting sites. -/
theorem pair_count (x : Row) (b : Bool) (T : Nat) (z : Int) (u v : Nat) :
    box (high x) (T+1) (z+2) u v ≤ 5 * box (pair x b) T z (u+1) (v+3) := by
  let f := pair x b
  rw [shift]
  have rows : box (fun t j => high x (t+1) (j+2)) T z u v ≤
      box (fun t j => f (t+0) (j+b.toNat) + f (t+0) (j+↑(b.toNat+1)) +
        f (t+0) (j+↑(b.toNat+2)) + f (t+1) (j+↑(b.toNat+1)) +
        f (t+1) (j+↑(b.toNat+2))) T z u v := box_mono (cover x b)
  rw [box_add,box_add,box_add,box_add] at rows
  have small : b.toNat ≤ 1 := by cases b <;> decide
  have fit := offset (T:=T) (z:=z) (u:=u) (v:=v) (U:=u+1) (V:=v+3) f
  have h₀ := fit 0 b.toNat (by omega) (by omega)
  have h₁ := fit 0 (b.toNat+1) (by omega) (by omega)
  have h₂ := fit 0 (b.toNat+2) (by omega) (by omega)
  have h₃ := fit 1 (b.toNat+1) (by omega) (by omega)
  have h₄ := fit 1 (b.toNat+2) (by omega) (by omega)
  change _ ≤ 5 * box f T z (u+1) (v+3)
  omega

/-- The horizontal interval extends from i−3q−1 through i+3q+2,
including both endpoints of every spatial pair counted below. -/
structure Rich (x : Row) (i : Int) (T q k : Nat) : Prop where
  apex : run x (T+1+q) i = true
  ones : 8^k ≤ 3^k * box (high x) T (i-3*q-1) (2*q+1) (6*q+4)
  zeros : (2*q)*(6*q+3) ≤ 3 * box (low x) T (i-3*q-1) (2*q+1) (6*q+4)
  pairs : ∀ b, 8^k ≤ 5*3^k * box (pair x b) T (i-3*q-1) (2*q+1) (6*q+3)

theorem rich (size : q = 2^k) (on_ : run x (T+1+q) i = true) : Rich x i T q k := by
  have highBox := around_high size on_
  rw [show i-3*↑q+1=i-3*↑q-1+2 by omega] at highBox
  refine ⟨on_,?_,?_,?_⟩
  · apply Nat.le_trans highBox
    apply Nat.mul_le_mul_left
    rw [shift]
    exact offset (high x) 1 2 (by omega) (by omega)
  · simpa only [Nat.add_sub_cancel,show 6*q+4-1=6*q+3 by omega] using
      lows x T (i-3*q-1) (2*q+1) (6*q+4)
  · intro b
    have h := Nat.mul_le_mul_left (3^k) (pair_count x b T (i-3*q-1) (2*q) (6*q))
    rw [Nat.mul_left_comm (3^k) 5, ← Nat.mul_assoc] at h
    exact Nat.le_trans highBox h

variable {S : Nat}

/-- For every dyadic q with 9q ≤ S, there is a rectangle from time
T to T+2q with at least (8/3)^k highs and (8/3)^k / 5 occurrences of
each spatial pair 01 and 10. The entire rectangle lies inside both
the forward cone of the seed and the past cone of the center at 4S. -/
theorem center_rectangle (size : q = 2^k) (large : 9*q ≤ S) :
    ∃ T, S ≤ T ∧ T+5*q+2 ≤ 4*S ∧ Rich Counter.one 0 T q k := by
  have pos : 0 < q := by rw [size];exact Nat.two_pow_pos k
  obtain ⟨t,lo,hi,on_⟩ := Center.Windows.one_by Center.single (s:=S+1+q) (by omega)
  refine ⟨t-(1+q),by omega,by omega,rich size ?_⟩
  rwa [show t-(1+q)+1+q=t by omega]

theorem inside (pos : 0 < q) (large : 9*q ≤ S) (start : S ≤ T)
    (stop : T+5*q+2 ≤ 4*S) {t : Nat} (time : T ≤ t) (last : t ≤ T+2*q)
    (left : -3*↑q-1 ≤ i) (right : i ≤ 3*↑q+2) :
    i.natAbs ≤ t ∧ i.natAbs+t ≤ 4*S := by omega

private theorem append (f : Nat → Nat) (a b : Nat) :
    sum f (a+b) = sum f a + sum (fun t => f (a+t)) b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [← Nat.add_assoc,sum,ih,sum,Nat.add_assoc]

private theorem collect (f : Nat → Int → Nat) (a b : Nat)
    (size : q = 2^k)
    (gain : ∀ T, Rich Counter.one 0 T q k → a ≤ b * box f T z (2*q+1) v)
    (m : Nat) : m*a ≤ b * box f 0 z (9*q*4^m) v := by
  induction m with
  | zero => simp
  | succ m ih =>
    let S := 9*q*4^m
    have large : 9*q ≤ S := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
    obtain ⟨T,left,right,h⟩ := center_rectangle size large
    have tail : box f T z (2*q+1) v ≤ box f S z (3*S) v := by
      apply sub_sum (r:=T-S) (by omega)
      intro t _
      dsimp only
      rw [show S+(T-S+t)=T+t by omega]
      exact Nat.le_refl _
    have newer := Nat.le_trans (gain T h) (Nat.mul_le_mul_left b tail)
    have join : box f 0 z (S+3*S) v = box f 0 z S v + box f S z (3*S) v := by
      simp only [box,append _ S (3*S),Nat.zero_add]
    rw [Nat.pow_succ,← Nat.mul_assoc,show 9*q*4^m*4=S+3*S by unfold S;omega,
      join,Nat.mul_add,Nat.succ_mul]
    exact Nat.add_le_add ih newer

/-- Sum the disjoint rectangles at m successive time scales. The same
strip crosses the fixed center at every scale. The first count is for
sites, the second for both orientations of adjacent spatial pairs. -/
theorem center_strip (k m : Nat) :
    let q : Nat := 2^k
    let n := 9*q*4^m
    m*8^k ≤ 3^k * box (high Counter.one) 0 ((0 : Int)-3*q-1) n (6*q+4) ∧
    ∀ b, m*8^k ≤ 5*3^k * box (pair Counter.one b) 0 ((0 : Int)-3*q-1) n (6*q+3) := by
  exact ⟨collect _ _ _ (q:=2^k) rfl (fun _ h => h.ones) m,
    fun b => collect _ _ _ (q:=2^k) rfl (fun _ h => h.pairs b) m⟩

end Rule30.Prize.Cone
