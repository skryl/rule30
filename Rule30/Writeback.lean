import Rule30.PulseChain

/-!
Writeback to independent operands in a Rule 30 pulse chain.

All indices below are in the frame travelling right one site per tick.
`cell x t j` is the physical bit at site j+t and time t. The ordinary
orbit has no external writes. `write` treats an intervention in a copy
of that orbit at the instant of a computed result. `restored` proves
the entire original interface returns with exactly one target updated.
`downstream` gives the response at another gate in this or any later
round. A chain may be arbitrarily long but each row has a finite chain.
-/
namespace Rule30.Writeback
open Pulse Pulse.Chain

variable {left x y : Row} {m t : Nat} {xs ys : List Stage} {b : Bool}

/-- The prepared portion includes m extra cells for a continuation. -/
def Same (m : Nat) (x y : Row) : Prop := ∀ j, -(m:Int) ≤ j → x j = y j

def put (x : Row) (i : Int) (z : Bool) : Row := fun k => if k = i then z else x k

theorem step_rows (x : Row) (t u : Nat) :
    cell x (t+u) = cell (cell x t) u := by
  induction u with
  | zero => funext j; simp
  | succ u ih =>
    funext j
    rw [← Nat.add_assoc,tick,tick,ih]

theorem Same.after (h : Same m x y) (t : Nat) : Same m (cell x t) (cell y t) := by
  intro i hi
  exact light_cone (fun j lo _ => h j (by omega))

theorem Same.trans {z : Row} (h : Same m x y) (k : Same m y z) : Same m x z :=
  fun i hi => (h i hi).trans (k i hi)

/-- Time and position of the output of the suffix ys. -/
def arrival (m : Nat) (xs ys : List Stage) := ticks (m + width m xs) ys

/-- Uniform bound for restoration at all stages, independent of the data. -/
def cycle (m : Nat) (ss : List Stage) := delay (width m ss) m

theorem cat (m : Nat) (xs ys : List Stage) :
    width m (xs ++ ys) = width m xs + width (m+width m xs) ys := by
  induction xs generalizing m with
  | nil => simp [width]
  | cons s xs ih => simp only [List.cons_append,width,ih,Nat.add_assoc]

theorem in_time (m : Nat) (xs ys : List Stage) :
    arrival m xs ys ≤ cycle m (xs ++ ys) := by
  have a := Nat.lt_two_pow_self (n:=width m (xs++ys)+m)
  unfold cycle delay
  rw [cat,spacing (m+width m xs) ys] at a ⊢
  unfold arrival
  omega

private theorem shift (x : Row) (d : Int) (t : Nat) (i : Int) :
    cell (fun j => x (j-d)) t i = cell x t (i-d) := by
  induction t generalizing i with
  | zero => simp
  | succ t ih =>
    rw [tick,tick,ih,ih,ih,show i+1-d = i-d+1 by omega,show i+2-d = i-d+2 by omega]

/-- Everything to the left of an arriving result is restored already,
including all its remaining operands, instructions and spacers. -/
theorem unused (left : Row) (m : Nat) (xs ys : List Stage) (b : Bool)
    (j : Int) (lo : -(m:Int) ≤ j) (hi : j < width m xs) :
    cell (seed left m (xs++ys) b) (arrival m xs ys) j =
      seed left m (xs++ys) b j := by
  induction xs generalizing left m j with
  | nil =>
    simp only [arrival,width,Nat.add_zero,List.nil_append] at *
    rw [compute _ _ _ _ _ lo (by omega),if_neg (by omega),left_side _ _ _ _ _ hi]
  | cons s xs ih =>
    rw [width] at hi
    simp only [List.cons_append,seed,arrival,width,← Nat.add_assoc,shift]
    exact ih _ _ _ (by omega) (by omega)

theorem output (left : Row) (m : Nat) (xs ys : List Stage) (b : Bool) :
    cell (seed left m (xs++ys) b) (arrival m xs ys) (width m xs) = value ys b :=
  checkpoint left m xs ys b

private theorem away (left : Row) (m : Nat) (ss : List Stage) (b : Bool) :
    Blank (seed left m ss b) (width m ss) := by
  induction ss generalizing left m with
  | nil =>
    intro i hi
    rw [width] at hi
    simp [seed,show ¬ i < 0 by omega,show i ≠ 0 by omega]
  | cons s ss ih =>
    intro i hi
    rw [width] at hi
    rw [seed]
    exact ih _ _ _ (by omega)

/-- Infinitely many launches using one physical copy of the chain. -/
theorem returns (h : Same m x (seed left m xs b)) (r : Nat) :
    Same m (cell x (r*cycle m xs)) (seed left m xs b) := by
  apply (h.after _).trans
  clear h
  induction r with
  | zero => intro j _; simp
  | succ r ih =>
    intro j hj
    rw [Nat.succ_mul,cycle,periodic (away _ _ _ _) _ m _ hj]
    exact ih _ hj

theorem read (h : Same m x (seed left m (xs++ys) b)) (r : Nat) :
    cell x (r*cycle m (xs++ys) + arrival m xs ys) (width m xs) = value ys b := by
  rw [step_rows,(returns h r).after _ _ (by omega),output]

theorem insensitive (left left' : Row) (m : Nat) (ss : List Stage)
    (b : Bool) (j : Int) (hj : 0 ≤ j) :
    seed left m ss b j = seed left' m ss b j := by
  induction ss generalizing left left' m j with
  | nil => simp [seed,if_neg (show ¬j < 0 by omega)]
  | cons s ss ih =>
    by_cases early : j < s.span m
    · rw [stage_cells _ _ _ _ _ j early,stage_cells _ _ _ _ _ j early]
      by_cases e : j = 0
      · simp [Stage.operand,raw,e]
      simp [Stage.operand,raw,show ¬j ≤ 0 by omega]
    simp only [seed]
    exact ih _ _ _ _ (by omega)

theorem lift_put (m : Nat) (xs : List Stage) (b : Bool)
    {ys zs : List Stage} {i : Int} {z : Bool}
    (h : ∀ l, seed l (m+width m xs) zs b =
      put (seed l (m+width m xs) ys b) i z) (left : Row) :
    seed left m (xs++zs) b = put (seed left m (xs++ys) b) (width m xs+i) z := by
  induction xs generalizing left m with
  | nil => simpa [width] using h left
  | cons s xs ih =>
    simp only [width,← Nat.add_assoc] at h
    funext j
    simp only [List.cons_append,seed,width,ih _ h,put,Int.natCast_add]
    simp only [show j-↑(s.span m) = ↑(width (m+s.span m) xs)+i ↔
      j = ↑(s.span m)+↑(width (m+s.span m) xs)+i by omega]

/-- Store a new target number at one stage. -/
def store (s : Stage) (z : Bool) : Stage := {s with target := z}

theorem target (left : Row) (m : Nat) (xs : List Stage) (s : Stage)
    (ys : List Stage) (b z : Bool) :
    seed left m (xs ++ store s z :: ys) b =
      put (seed left m (xs ++ s :: ys) b) (width m xs) z := by
  have h (n : Nat) (l : Row) :
      seed l n (store s z :: ys) b = put (seed l n (s :: ys) b) 0 z := by
    funext j
    by_cases early : j < s.span n
    · rw [put,stage_cells _ _ (store s z) _ _ j early,stage_cells _ _ _ _ _ j early]
      by_cases e : j = 0
      · simp [Stage.operand,store,raw,e]
      simp [Stage.operand,store,raw,e]
    have pos := s.fits n
    rw [put,if_neg (by omega)]
    simp only [seed]
    have span : (store s z).span n = s.span n := rfl
    exact insensitive _ _ _ _ _ _ (by omega)
  simpa using lift_put m xs b (h _) left

/-- To replace a result by z, the corresponding stored target is z XOR
the gated incoming pulse. -/
def encode (s : Stage) (p z : Bool) := store s (z ^^ (s.allow && p))

theorem encode_ok (s : Stage) (p z : Bool) : (encode s p z).act p = z := by
  change (z ^^ (s.allow && p) ^^ (s.allow && p)) = z
  cases z <;> cases s.allow <;> cases p <;> decide

/-- Change a physical result in a diagnostic copy. From that instant,
the copy is indistinguishable on the full prepared region from an
ordinary launch with exactly the specified target replaced. -/
theorem write {s : Stage} (h : Same m x (seed left m (xs ++ s :: ys) b)) (z : Bool) :
    let t := arrival m xs (s::ys)
    let s' := encode s (value ys b) z
    Same m (put (cell x t) (width m xs) z)
      (cell (seed left m (xs ++ s' :: ys) b) t) := by
  intro t s' j hj
  have times : t = arrival m xs (s'::ys) := rfl
  have changed : seed left m (xs ++ s' :: ys) b =
      put (seed left m (xs ++ s :: ys) b) (width m xs)
        (z ^^ (s.allow && value ys b)) := target _ _ _ _ _ _ _
  unfold put
  split
  · rename_i e
    rw [e,times,output]
    exact (encode_ok _ _ _).symm
  rw [h.after _ _ hj]
  by_cases lo : j < width m xs
  · rw [unused _ _ _ _ _ _ hj lo,times,unused _ _ _ _ _ _ hj lo,changed,
      put,if_neg (by omega)]
  rw [changed]
  apply light_cone
  intro k low high
  rw [put,if_neg (by omega)]

/-- At any point in a pass, agreement with a model gives the whole
model again on every return to the launch phase. -/
theorem resume (h : Same m x (cell (seed left m xs b) t))
    (ht : t ≤ cycle m xs) (r : Nat) :
    Same m (cell x (cycle m xs-t+r*cycle m xs)) (seed left m xs b) := by
  apply (h.after _).trans
  rw [← step_rows,show t+(cycle m xs-t+r*cycle m xs) = (r+1)*cycle m xs by
    rw [Nat.succ_mul]; omega]
  exact returns (fun _ _ => rfl) _

/-- The corrected operand and every other site of the prepared row
return together. This is a new input to `write` at any address. -/
theorem restored {s : Stage} (h : Same m x (seed left m (xs ++ s :: ys) b))
    (z : Bool) (r : Nat) :
    let t := arrival m xs (s::ys)
    let s' := encode s (value ys b) z
    let period := cycle m (xs ++ s :: ys)
    Same m (cell (put (cell x t) (width m xs) z) (period-t+r*period))
      (seed left m (xs ++ s' :: ys) b) := by
  intro t s' period
  have cycles : period = cycle m (xs ++ s' :: ys) := by
    unfold period cycle
    rw [cat,cat]; rfl
  have lim : t ≤ period := in_time _ _ _
  rw [cycles] at lim ⊢
  exact resume (write h z) lim r

theorem append (m : Nat) (xs ys zs : List Stage) :
    arrival m xs (ys++zs) = ticks (m+width m xs) ys + arrival m (xs++ys) zs := by
  suffices ∀ n, ticks n (ys++zs) = ticks n ys + ticks (n+width n ys) zs by
    unfold arrival
    rw [this,cat,Nat.add_assoc]
  clear xs m
  induction ys with
  | nil => simp [ticks,width]
  | cons s ys ih =>
    intro n
    rw [List.cons_append,ticks,ticks,width,ih]
    rw [Nat.add_assoc]
    simp only [Nat.add_assoc]
    omega

theorem compose (xs ys : List Stage) (b : Bool) :
    value (xs++ys) b = value xs (value ys b) := by simp [value]

/-- Starting at a computed cell, the rest of this pass or any later
pass is obtained by running the same downstream gates. -/
theorem continue_at {ws : List Stage}
    (h : Same m x (cell (seed left m ((xs++ws) ++ ys) b)
      (arrival m (xs++ws) ys))) (r : Nat) :
    cell x (r*cycle m ((xs++ws) ++ ys) + ticks (m+width m xs) ws)
      (width m xs) = value ws (value ys b) := by
  have e := h.after (r*cycle m ((xs++ws) ++ ys) +
    ticks (m+width m xs) ws) (width m xs) (by omega)
  rw [e,← step_rows,show arrival m (xs++ws) ys +
      (r*cycle m ((xs++ws) ++ ys) + ticks (m+width m xs) ws) =
      r*cycle m ((xs++ws) ++ ys)+arrival m xs (ws++ys) by rw [append]; omega,
    List.append_assoc]
  rw [read (m:=m) (xs:=xs) (ys:=ws++ys) (left:=left) (b:=b) (fun _ _ => rfl),
    compose]

/-- Read the new operand after any number of intervening gates.
Round zero reads the effect in the current pass. A positive r
uses the same downstream gates again, on the same physical orbit. -/
theorem downstream {s : Stage} {ws : List Stage}
    (h : Same m x (seed left m ((xs++ws) ++ s :: ys) b)) (z : Bool) (r : Nat) :
    let t := arrival m (xs++ws) (s::ys)
    let period := cycle m ((xs++ws) ++ s :: ys)
    let wait := ticks (m+width m xs) ws
    cell (put (cell x t) (width m (xs++ws)) z)
      (r*period + wait) (width m xs) = value ws z := by
  intro t period wait
  let s' := encode s (value ys b) z
  have cycles : period = cycle m ((xs++ws) ++ s' :: ys) := by
    unfold period cycle
    rw [cat,cat m (xs++ws) (s'::ys)]; rfl
  rw [cycles,show wait = ticks (m+width m xs) ws from rfl]
  have eq : value (s' :: ys) b = z := encode_ok _ _ _
  exact (continue_at (xs:=xs) (ws:=ws) (ys:=s'::ys) (write h z) r).trans
    (congrArg (value ws) eq)

end Rule30.Writeback
