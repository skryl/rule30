import Rule30.Diagonal
import Rule30.Cascade

/-!
Disjoint observations of successive diagonal passes. Every observed
prefix grows by four digits per pass. The only change to the ordinary
orbit is when explicitly considering the separate intervention theorem.
-/
namespace Rule30.Diagonal.Sweep

def width (m n : Nat) := m + 4*n
def offset (m n : Nat) := 2^(2*width m (n+1))
def start (m n : Nat) := n + offset m n

theorem disjoint (m : Nat) {n k : Nat} (lt : n < k) :
    n + offset m n + width m (n+1) < k + offset m k := by
  have a : 2*width m (n+1) < offset m n := Nat.lt_two_pow_self
  have b : 2 * offset m n ≤ offset m k := by
    rw [offset,offset,Nat.mul_comm,← Nat.pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by unfold width;omega)
  omega

theorem powers_add (u : Tape) (a b : Nat) :
    powers u (a+b) = powers (powers u a) b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [← Nat.add_assoc,powers,ih,powers]

def carry (u : Tape) : Nat → Digit
  | 0 => zero
  | j+1 => u j

theorem cell (u : Tape) (j : Nat) : turn u j = send (u j) (carry (turn u) j) := by
  cases j <;> rfl

/-- The prefix clock holds for every infinite tape, even after a
logical substitution. The second bit, then the first, each cost at
most one doubling of the clock for the preceding prefix. -/
theorem period (u : Tape) (i t : Nat) :
    powers u (t+2^(2*(i+1))) i = powers u t i := by
  induction i using Nat.strongRecOn generalizing t with
  | ind i ih =>
    let p := 2^(2*i)
    let c (k : Nat) := carry (powers u (k+1)) i
    have pc (k : Nat) : c (k+p) = c k := by
      unfold c
      rw [show k+p+1=k+1+p by omega]
      cases i with
      | zero => rfl
      | succ i => exact ih i (by omega) (k+1)
    have e (k : Nat) : powers u (k+1) i = send (powers u k i) (c k) :=
      cell (powers u k) i
    have s (k : Nat) : (powers u (k+p+p) i).2 = (powers u k i).2 :=
      Cascade.toggle_period (fun v => (powers u v i).2)
        (fun v => (c v).1 || (c v).2) p
        (fun v => by dsimp only;rw [e];rfl) (fun v => by dsimp only;rw [pc]) k
    have f := Cascade.toggle_period (fun v => (powers u v i).1)
      (fun v => (powers u v i).2 || (c v).1) (p+p)
      (fun v => by dsimp only;rw [e];rfl)
      (fun v => by dsimp only;rw [← Nat.add_assoc,s,pc,pc]) t
    have z : 2^(2*(i+1)) = p+p+(p+p) := by
      rw [Nat.mul_add,Nat.mul_one,Nat.pow_add]
      change p*4=_
      omega
    rw [z,← Nat.add_assoc]
    exact Prod.ext f (by rw [← Nat.add_assoc,s,← Nat.add_assoc,s])

theorem prefix_period (u : Tape) (t : Nat) {i w : Nat} (hi : i < w) :
    powers u (t + 2^(2*w)) i = powers u t i := by
  obtain ⟨q,e⟩ := Nat.pow_dvd_pow 2 (show 2*(i+1) ≤ 2*w by omega)
  rw [e]
  clear e
  induction q with
  | zero => simp
  | succ q prev => rw [Nat.mul_succ,← Nat.add_assoc,period,prev]

variable {x : Row} {m n i : Nat}

theorem orbit (h : Blank x) (s k : Nat) :
    pairAt x (s+k) = powers (pairAt x s) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [← Nat.add_assoc,h.advance,ih,powers]

theorem read_at (h : Blank x) (s : Nat) {w : Nat} (hi : i < w) :
    pairAt x (s+2^(2*w)) i = pairAt x s i := by
  rw [orbit h]
  simpa [powers] using prefix_period (pairAt x s) 0 hi

theorem input (h : Blank x) (hi : i < width m (n+1)) :
    pairAt x (n+offset m n) i = pairAt x n i :=
  read_at h n hi

theorem output (h : Blank x) (hi : i < width m (n+1)) :
    pairAt x (n+1+offset m n) i = pairAt x (n+1) i :=
  read_at h (n+1) hi

theorem link (h : Blank x) (hi : i < width m (n+1)) :
    pairAt x (n+1+offset m n) i = pairAt x (n+1+offset m (n+1)) i :=
  (output h hi).trans (input h (by unfold width at *;omega)).symm

/-- At the later tick the second reading is on the same two rays as
the first. The physical sites have moved right by the waiting time. -/
theorem physical (x : Row) (s j : Nat) :
    pairAt x s j =
    (run x (s+j) (↑(s+j) - 2*(j:Int) - 1),
      run x (s+j) (↑(s+j) - 2*(j:Int))) := by
  unfold pairAt Carrier.ray
  congr 2 <;> omega

/-! ## One actual substitution in a copy of the physical orbit

At tick w+i, replace one pair of sites by d. All earlier measurements
are from x. All later measurements are from ordinary evolution of that
one revised row. No other site or later row is set by the observer.
-/

def plant (x : Row) (w i : Nat) (d : Digit) : Row := fun j =>
  if j = (w:Int)-i-1 then d.1 else
  if j = (w:Int)-i then d.2 else run x (w+i) j

def history (x : Row) (w i : Nat) (d : Digit) (t : Nat) : Row := fun j =>
  if t < w+i then Carrier.ray x t j else
    run (plant x w i d) (t-(w+i)) (j-t)

def branch (x : Row) (w i : Nat) (d : Digit) (s : Nat) : Tape := fun j =>
  (history x w i d (s+j) (2*(s:Int)-1), history x w i d (s+j) (2*(s:Int)))

variable {w : Nat} {d : Digit}

theorem later (x : Row) (w i : Nat) (d : Digit) (s j : Nat) (le : w+i ≤ s+j) :
    branch x w i d s j =
    (run (plant x w i d) (s+j-(w+i)) (↑(s+j) - 2*(j:Int) - 1),
      run (plant x w i d) (s+j-(w+i)) (↑(s+j) - 2*(j:Int))) := by
  simp only [branch,history,if_neg (Nat.not_lt.mpr le)]
  congr 2 <;> omega

theorem written (x : Row) (w i : Nat) (d : Digit) : branch x w i d w i = d := by
  rw [later _ _ _ _ _ _ (Nat.le_refl _),Nat.sub_self,run]
  simp [plant,show (↑w:Int)+↑i-2*↑i-1=↑w-↑i-1 by omega,
    show (↑w:Int)+↑i-2*↑i=↑w-↑i by omega,show (↑w:Int)-↑i≠↑w-↑i-1 by omega]

private theorem history_step (t : Nat) (j : Int)
    (other : t+1=w+i → j ≠ 2*(w:Int)-1 ∧ j ≠ 2*(w:Int)) :
    history x w i d (t+1) j =
      localRule (history x w i d t (j-2)) (history x w i d t (j-1))
        (history x w i d t j) := by
  by_cases pre : t+1 < w+i
  · simp only [history,if_pos pre,if_pos (show t<w+i by omega),Carrier.advance]
  by_cases event : t+1 = w+i
  · have a : j-↑(t+1) ≠ (w:Int)-i-1 := by have := other event;omega
    have b : j-↑(t+1) ≠ (w:Int)-i := by have := other event;omega
    simp only [history,if_neg pre,if_pos (show t<w+i by omega),
      show t+1-(w+i)=0 by omega,run,plant,if_neg a,if_neg b]
    rw [← event]
    exact Carrier.advance x t j
  simp only [history,if_neg pre,if_neg (show ¬t<w+i by omega),
    show t+1-(w+i)=t-(w+i)+1 by omega,run,step]
  congr 2 <;> omega

private theorem leading (h : Blank x) (t : Nat) (j : Int) (hi : 2*(t:Int) < j) :
    history x w i d t j = false := by
  induction t generalizing j with
  | zero =>
    unfold history
    split
    · exact h.leading _ _ hi
    · simp only [show 0-(w+i)=0 by omega,run,plant]
      split
      · omega
      split
      · omega
      rw [show w+i=0 by omega,run]
      exact h _ (by omega)
  | succ t ih =>
    rw [history_step _ _ (by intro e;omega),ih _ (by omega),ih _ (by omega),ih _ (by omega)]
    rfl

private theorem below (x : Row) (w i : Nat) (d : Digit) (t : Nat)
    (j : Int) (lo : j ≤ 2*(w:Int)-2) :
    history x w i d t j = Carrier.ray x t j := by
  induction t generalizing j with
  | zero =>
    unfold history
    split
    · rfl
    · simp only [show 0-(w+i)=0 by omega,run,plant]
      rw [if_neg (by omega),if_neg (by omega),show w+i=0 by omega]
      rfl
  | succ t ih =>
    rw [history_step _ _ (by intro e;omega),Carrier.advance,ih _ (by omega),
      ih _ (by omega),ih _ lo]

/-- The complete input diagonal is unchanged even at digits whose
scheduled input time lies after the intervention. -/
theorem prior (x : Row) (w i : Nat) (d : Digit) (s : Nat) (lt : s < w) :
    branch x w i d s = pairAt x s := by
  funext j
  rw [branch,pairAt,below _ _ _ _ _ _ (by omega),below _ _ _ _ _ _ (by omega)]

private theorem branch_step (h : Blank x) (s j : Nat)
    (ne : s+1=w → j≠i) :
    branch x w i d (s+1) j =
      send (branch x w i d s j) (carry (branch x w i d (s+1)) j) := by
  have c : carry (branch x w i d (s+1)) j =
      (history x w i d (s+j) (2*(s:Int)+1),history x w i d (s+j) (2*(s:Int)+2)) := by
    cases j with
    | zero =>
      rw [leading h _ _ (by omega),leading h _ _ (by omega)]
      rfl
    | succ j =>
      rw [carry,branch]
      congr 2 <;> omega
  rw [c]
  have l : s+j+1=w+i →
      2*(s:Int)+1 ≠ 2*(w:Int)-1 ∧ 2*(s:Int)+1 ≠ 2*(w:Int) := by
    intro e
    by_cases a : s+1=w
    · have := ne a;omega
    omega
  have r : s+j+1=w+i →
      2*(s:Int)+2 ≠ 2*(w:Int)-1 ∧ 2*(s:Int)+2 ≠ 2*(w:Int) := by
    intro e
    by_cases a : s+1=w
    · have := ne a;omega
    omega
  simp only [branch,send,show s+1+j=s+j+1 by omega,
    show 2*(↑(s+1):Int)-1=2*↑s+1 by omega,show 2*(↑(s+1):Int)=2*↑s+2 by omega,
    show 2*(s:Int)+2-1=2*(s:Int)+1 by omega,history_step _ _ l,history_step _ _ r]
  congr 3 <;> omega

/-- Recompute the whole pass on u, replacing only digit i of its
output by d. The following carry is d. No later input digit changes. -/
def splice (u : Tape) (i : Nat) (d : Digit) : Tape
  | 0 => if i=0 then d else send (u 0) zero
  | j+1 => if i=j+1 then d else send (u (j+1)) (splice u i d j)

theorem splice_at (u : Tape) (i : Nat) (d : Digit) : splice u i d i = d := by
  cases i <;> simp [splice]

theorem splice_step (u : Tape) (i : Nat) (d : Digit) (j : Nat) (ne : j≠i) :
    splice u i d j = send (u j) (carry (splice u i d) j) := by
  cases j <;> simp [splice,carry,Ne.symm ne]

theorem splice_before (u : Tape) (i : Nat) (d : Digit) (j : Nat) (lt : j<i) :
    splice u i d j = turn u j := by
  induction j with
  | zero => rw [splice,if_neg (by omega),turn]
  | succ j ih => rw [splice,if_neg (by omega),ih (by omega),turn]

theorem splice_input (u : Tape) (i : Nat) (d : Digit) (j : Nat) :
    undo (splice u i d) j =
      if i=j then takeBack d (carry (turn u) j) else u j := by
  have e : undo (splice u i d) j = takeBack (splice u i d j) (carry (splice u i d) j) := by
    cases j <;> rfl
  rw [e]
  split
  · rename_i he
    subst j
    rw [splice_at]
    cases i with
    | zero => rfl
    | succ i => rw [carry,carry,splice_before _ _ _ _ (by omega)]
  · rename_i ne
    rw [splice_step _ _ _ _ (Ne.symm ne)]
    simp [takeBack,send,localRule,Bool.xor_assoc]

theorem changed (h : Blank x) (s i : Nat) (d : Digit) :
    branch x (s+1) i d (s+1) = splice (pairAt x s) i d := by
  funext j
  induction j with
  | zero =>
    by_cases e : i=0
    · subst i;rw [written,splice_at]
    rw [branch_step h _ _ (by omega),prior _ _ _ _ _ (by omega),splice,if_neg e]
    rfl
  | succ j ih =>
    by_cases e : i=j+1
    · subst i;rw [written,splice_at]
    rw [branch_step h _ _ (by omega),prior _ _ _ _ _ (by omega),carry,ih,splice,if_neg e]

theorem subsequent (h : Blank x) {s : Nat} (le : w ≤ s) :
    branch x w i d (s+1) = turn (branch x w i d s) := by
  funext j
  induction j with
  | zero => rw [branch_step h _ _ (by omega)];rfl
  | succ j ih => rw [branch_step h _ _ (by omega),carry,ih,turn]

theorem continuous (h : Blank x) (w i : Nat) (d : Digit) (k : Nat) :
    branch x w i d (w+k) = powers (branch x w i d w) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [← Nat.add_assoc,subsequent h (by omega),ih,powers]

def rewind (v : Tape) : Nat → Tape
  | 0 => v
  | k+1 => undo (rewind v k)

theorem returned (v : Tape) (k : Nat) : powers (rewind v k) k = v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [rewind,show k+1=1+k by omega,powers_add]
    change powers (turn (undo (rewind v k))) k = _
    rw [(inverse _).2,ih]

/-- A single logical tape for *all* subsequent sweeps. Undo the extra
turns used to schedule the edited pass. Only the description of the
suffix uses this inverse. The physical trajectory runs forward. -/
def revised (x : Row) (m n i : Nat) (d : Digit) :=
  rewind (splice (pairAt x (n+offset m n)) i d) (offset m n)

private theorem offset_le {k : Nat} (m : Nat) (le : n ≤ k) : offset m n ≤ offset m k :=
  Nat.pow_le_pow_right (by decide) (by unfold width;omega)

theorem revised_prefix (h : Blank x) (i : Nat) (d : Digit)
    {j : Nat} (hj : j < width m (n+1)) :
    revised x m n i d j = splice (pairAt x n) i d j := by
  have p : powers (revised x m n i d) (offset m n) j = revised x m n i d j := by
    simpa [offset,powers] using prefix_period (revised x m n i d) 0 hj
  rw [←p,revised,returned]
  clear p
  induction j with
  | zero => rw [splice,splice,input h hj]
  | succ j ih => rw [splice,splice,input h hj,ih (by omega)]

theorem origin (h : Blank x) (m n i : Nat) (d : Digit) :
    branch x (n+1+offset m n) i d (n+1+offset m n) =
    powers (revised x m n i d) (offset m n) := by
  rw [revised,returned,show n+1+offset m n=n+offset m n+1 by omega,changed h]

/-- Every later disjoint input, including newly exposed digits, is
an iterate of the same revised infinite tape. -/
theorem future (h : Blank x) (i : Nat) (d : Digit) {k j : Nat}
    (le : n+1 ≤ k) (hj : j < width m (k+1)) :
    branch x (n+1+offset m n) i d (k+offset m k) j =
      powers (revised x m n i d) (k-(n+1)) j := by
  have o := offset_le m (show n ≤ k by omega)
  let r := k+offset m k-(n+1+offset m n)
  have p : k+offset m k=n+1+offset m n+r := by unfold r;omega
  rw [p,continuous h,origin h,← powers_add,
    show offset m n+r = k-(n+1)+offset m k by unfold r;omega]
  exact prefix_period _ _ hj

theorem next_visit (h : Blank x) (d : Digit) (hi : i < width m (n+1)) :
    branch x (n+1+offset m n) i d (n+1+offset m (n+1)) i = d := by
  rw [future h i d (Nat.le_refl _) (by unfold width at *;omega),Nat.sub_self,powers,
    revised_prefix h i d hi,splice_at]

theorem future_output (h : Blank x) (i : Nat) (d : Digit) {k j : Nat}
    (le : n+1 ≤ k) (hj : j < width m (k+1)) :
    branch x (n+1+offset m n) i d (k+1+offset m k) j =
      powers (revised x m n i d) (k-(n+1)+1) j := by
  have o := offset_le m (show n ≤ k by omega)
  let r := k+1+offset m k-(n+1+offset m n)
  have p : k+1+offset m k=n+1+offset m n+r := by unfold r;omega
  rw [p,continuous h,origin h,← powers_add,
    show offset m n+r = k-(n+1)+1+offset m k by unfold r;omega]
  exact prefix_period _ _ hj

/-- The complete part already in use is recomputed by the new carry.
For later cells the exact continuation is given by revised. -/
theorem next_tape (h : Blank x) (i : Nat) (d : Digit)
    {j : Nat} (hj : j < width m (n+1)) :
    branch x (n+1+offset m n) i d (n+1+offset m (n+1)) j = splice (pairAt x n) i d j := by
  rw [future h i d (Nat.le_refl _) (by unfold width at *;omega),Nat.sub_self,powers,
    revised_prefix h i d hj]

def site (s i : Nat) (right : Bool) : Int :=
  if right then (s:Int)-i else (s:Int)-i-1

def pick (p : Digit) (right : Bool) := if right then p.2 else p.1
def flip (p : Digit) (right : Bool) : Digit :=
  if right then (p.1,!p.2) else (!p.1,p.2)
def toggle (y : Row) (j : Int) : Row := fun p => if p=j then !y p else y p

theorem read_site (x : Row) (s i : Nat) (r : Bool) :
    run x (s+i) (site s i r) = pick (pairAt x s i) r := by
  rw [physical]
  cases r <;> simp only [site,pick,Bool.false_eq_true,if_false,if_true] <;> congr 1 <;> omega

theorem only_one (x : Row) (s i : Nat) (r : Bool) :
    plant x s i (flip (pairAt x s i) r) = toggle (run x (s+i)) (site s i r) := by
  have a : (pairAt x s i).1 = run x (s+i) ((s:Int)-i-1) :=
    (read_site x s i false).symm
  have b : (pairAt x s i).2 = run x (s+i) ((s:Int)-i) :=
    (read_site x s i true).symm
  funext j
  cases r <;> simp only [plant,toggle,flip,site,Bool.false_eq_true,if_false,if_true,a,b]
  all_goals
    by_cases l : j=(s:Int)-i-1
    · simp [l,show (s:Int)-i-1≠(s:Int)-i by omega]
    by_cases h : j=(s:Int)-i
    · simp [h,show (s:Int)-i≠(s:Int)-i-1 by omega]
    simp [l,h]

theorem read_later (x : Row) (w i : Nat) (d : Digit) (s : Nat) (r : Bool) (le : w ≤ s) :
    run (plant x w i d) (s-w) (site s i r) = pick (branch x w i d s i) r := by
  rw [later _ _ _ _ _ _ (by omega),show s+i-(w+i)=s-w by omega]
  cases r <;> simp only [site,pick,Bool.false_eq_true,if_false,if_true] <;> congr 1 <;> omega

/-- Toggle exactly one physical output cell, then run ordinary Rule 30.
At its next scheduled read the same ray still has the opposite value.
The comparison is against the unedited orbit at the new time and site. -/
theorem one_flip (h : Blank x) (hi : i < width m (n+1)) (r : Bool) :
    let s := n+1+offset m n
    let k := n+1+offset m (n+1)
    run (toggle (run x (s+i)) (site s i r)) (k-s) (site k i r) =
      !(run x (k+i) (site k i r)) := by
  have a : offset m n ≤ offset m (n+1) := offset_le m (Nat.le_succ n)
  dsimp only
  rw [← only_one,read_later _ _ _ _ _ _ (by omega),next_visit h _ hi,
    read_site,link h hi]
  cases r <;> rfl

end Rule30.Diagonal.Sweep
