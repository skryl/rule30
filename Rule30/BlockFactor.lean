import Rule30.BlockLabels

/-!
Total block decoders for Rule 30. The next labels may depend on the
entire array of previous labels. No locality, radius or computability
condition on the proposed factor map is used.
-/

namespace Rule30.BlockTrace
open Arithmetic Transit

variable {α : Type} {m p : Nat} {d : Tape → α} {s : Int}

/-- The samples in a block ending at i, in order from east to west. -/
def window (x : Row) (i : Int) : Tape := fun j => x (i-(j:Int))

/-- Block ends at o, o+m, o-m and so on. -/
def SameAt (m : Nat) (d : Tape → α) (x y : Row) (o : Int) : Prop :=
  ∀ k : Int, d (window x (o+k*m)) = d (window y (o+k*m))

/-- Relabelling is deterministic after p ticks and a signed drift s. -/
def Determines (m p : Nat) (s : Int) (d : Tape → α) : Prop :=
  ∀ x y, SameAt m d x y 0 → SameAt m d (run x p) (run y p) s

private def shift (o : Int) (x : Row) : Row := fun i => x (o+i)

private theorem shifted (o : Int) (x : Row) (t : Nat) (i : Int) :
    run (shift o x) t i = run x t (o+i) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    simp only [run,step,ih,Int.add_sub_assoc,Int.add_assoc]

private theorem move (o : Int) (x : Row) (t : Nat) (i : Int) :
    window (run (shift o x) t) i = window (run x t) (o+i) := by
  funext j
  simp only [window,shifted,Int.add_sub_assoc]

theorem Determines.later (h : Determines m p s d) {x y : Row}
    (eq : SameAt m d x y 0) (n : Nat) :
    SameAt m d (run x (p*n)) (run y (p*n)) (s*n) := by
  induction n with
  | zero => simpa [run] using eq
  | succ n ih =>
    let u := run x (p*n)
    let v := run y (p*n)
    have f : SameAt m d (shift (s*n) u) (shift (s*n) v) 0 := by
      intro k
      have e := move (s*n) u 0 (0+k*m)
      have a := move (s*n) v 0 (0+k*m)
      simp only [run,Int.zero_add] at e a
      rw [Int.zero_add,e,a]
      exact ih k
    intro k
    have g := h _ _ f k
    rw [move,move] at g
    unfold u v at g
    rw [Nat.mul_succ,run_add,run_add,Int.natCast_succ,Int.mul_add,Int.mul_one,
      Int.add_assoc]
    exact g

/-- At these multiples of p the drift aligns with the eastward rays. -/
theorem Determines.aligned (h : Determines m p s d) {x y : Row}
    (eq : SameAt m d x y 0) (n : Nat) :
    let t := p*(n*m)
    d (window (run x t) t) = d (window (run y t) t) := by
  have a := h.later eq (n*m) (((p:Int)-s)*n)
  have e : s*↑(n*m) + (((p:Int)-s)*n)*m = ↑(p*(n*m)) := by
    simp only [Int.natCast_mul,Int.sub_mul,Int.mul_assoc]
    omega
  rw [e] at a
  exact a

theorem initial {z : X} {x : Tape} : Agree m (window (seed m z x) 0) x := by
  intro i hi
  unfold window seed
  rw [if_neg (by omega),show (-(0-(i:Int))).toNat=i by omega,if_pos hi]

theorem joined (hm : 0<m) (loc : Local m d) (z : X) {x y : Tape} (a : d x = d y) :
    SameAt m d (seed m z x) (seed m z y) 0 := by
  intro k
  by_cases h : k=0
  · rw [h,Int.zero_mul,Int.add_zero]
    exact (loc initial).trans (a.trans (loc initial).symm)
  apply loc
  intro i hi
  have e : k*m ≥ (m:Int) ∨ k*m ≤ -(m:Int) := by
    by_cases pos : 0<k
    · left
      simpa using Int.mul_le_mul_of_nonneg_right (show (1:Int) ≤ k by omega)
        (show (0:Int) ≤ m by omega)
    · right
      simpa using Int.mul_le_mul_of_nonneg_right (show k ≤ -1 by omega)
        (show (0:Int) ≤ m by omega)
  unfold window seed
  split
  · rfl
  · rw [if_neg (by omega),if_neg (by omega)]

theorem Determines.regular (h : Determines m p s d) (hm : 0<m) (hp : 0<p)
    (loc : Local m d) : Regular m (p*m) d := by
  refine ⟨loc,Nat.mul_pos hp hm,?_⟩
  intro n z x y a
  rw [Nat.mul_assoc, Nat.mul_comm m n]
  have b := h.aligned (joined hm loc z a) n
  have raw (u : Tape) (t : Nat) :
      d (window (run (seed m z u) t) t) = d (scan (path z t) u) :=
    loc fun i hi => register m z u t i hi
  exact (raw x _).symm.trans (b.trans (raw y _))


/-- Two exteriors differ at site 1 only. The effect on the facing
storage bit is the parity of the zeros seen on the next eastern ray. -/
private def response (z : X) (t : Nat) :=
  scan (path (cons false z) t) (fun _ => false) 0 ^^
  scan (path (cons true z) t) (fun _ => false) 0

private theorem next_response (z : X) (t : Nat) :
    response z (t+1) = (response z t ^^ !(steps z t).val 0) := by
  have e : steps (cons true z) t = cons (!((steps (cons false z) t).val 0)) (steps z t) ∧
      tail (steps (cons false z) t) = steps z t := by
    induction t with
    | zero => exact ⟨rfl,rfl⟩
    | succ t ih =>
      rw [steps,steps,ih.1,next_cons,steps,next_tail,ih.2]
      refine ⟨?_,rfl⟩
      have a : (steps (cons false z) t).val 1 = (steps z t).val 0 :=
        congrArg (fun u : X => u.val 0) ih.2
      have b : (steps (cons false z) t).val 2 = (steps z t).val 1 :=
        congrArg (fun u : X => u.val 1) ih.2
      congr 1
      change _ = !((steps (cons false z) t).val 0 ^^
        ((steps (cons false z) t).val 1 || (steps (cons false z) t).val 2))
      rw [a,b]
      simp
  have u (x : X) :
      scan (path x (t+1)) (fun _ => false) 0 =
        (scan (path x t) (fun _ => false) 0 ^^ ((steps x t).val 0 || (steps x t).val 1)) := by
    rw [path_add,scan_append]
    rfl
  unfold response
  rw [u,u,e.1]
  have f : (steps (cons false z) t).val 1 = (steps z t).val 0 :=
    congrArg (fun a : X => a.val 0) e.2
  rw [f]
  exact (show ∀ a b q r : Bool,
    ((a ^^ (q || r)) ^^ (b ^^ (!q || r))) = ((a ^^ b) ^^ !r) by decide) _ _ _ _

/-- For any chosen positive time one background makes the bit visible. -/
private theorem visible (hp : 0<p) : ∃ z, response z p = true := by
  cases p with
  | zero => omega
  | succ t =>
    have z (i : Nat) : steps zero i = zero := by
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [steps,ih]
        apply Subtype.ext
        rfl
    have same (i : Nat) (le : i ≤ t) :
        response (pulse (2*t)) i = response zero i := by
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [next_response,next_response,ih (by omega),z,
          arrival _ _ _ (by omega),decide_eq_false (by omega : 0+2*i ≠ 2*t)]
        rfl
    cases q : response zero t
    · exact ⟨zero,by rw [next_response,z,q];rfl⟩
    · refine ⟨pulse (2*t),?_⟩
      rw [next_response,same _ (by omega),q,arrival _ _ _ (by omega),
        decide_eq_true (by omega : 0+2*t = 2*t)]
      rfl
private theorem east_seeds (loc : Local (m+1) d) (b : Blind d m) (z : X) :
    SameAt (m+1) d (seed (m+1) (cons false z) (fun _ => false))
      (seed (m+1) (cons true z) (fun _ => false)) 0 := by
  let x := seed (m+1) (cons false z) (fun _ => false)
  let y := seed (m+1) (cons true z) (fun _ => false)
  have outside (i : Int) (a : i ≠ 1) : x i = y i := by
    unfold x y seed
    split
    · have e : (i-1).toNat = (i-2).toNat+1 := by omega
      rw [e]
      rfl
    · rfl
  intro k
  change d (window x _) = d (window y _)
  by_cases h : k=1
  · rw [h,Int.one_mul,Int.zero_add]
    refine (b _).symm.trans (loc ?_)
    intro i hi
    by_cases e : i=m
    · subst i
      rw [Controlled.put_here]
      unfold window
      rw [show (↑(m+1):Int)-↑m=1 by omega]
      rfl
    · rw [Controlled.put_other e]
      exact outside _ (by omega)
  · have e : k*↑(m+1) ≤ (0:Int) ∨ (2:Int)*↑(m+1) ≤ k*↑(m+1) := by
      by_cases l : k ≤ 0
      · exact Or.inl (Int.mul_nonpos_of_nonpos_of_nonneg l (by omega))
      · exact Or.inr (Int.mul_le_mul_of_nonneg_right (by omega) (by omega))
    apply loc
    intro i hi
    unfold window
    exact outside _ (by omega)

theorem Determines.east (h : Determines (m+1) p s d) (hp : 0 < p)
    (loc : Local (m+1) d) (b : Blind d m) : ∃ x y, d x = d y ∧ x 0 ≠ y 0 := by
  let t := p * (1*(m+1))
  obtain ⟨z,e⟩ := visible (show 0<t from Nat.mul_pos hp (by omega))
  let u := fun _ : Nat => false
  let x := seed (m+1) (cons false z) u
  let y := seed (m+1) (cons true z) u
  refine ⟨window (run x t) t,window (run y t) t,h.aligned (east_seeds loc b z) 1,?_⟩
  unfold response at e
  unfold x y window u
  rw [register _ _ _ _ _ (by omega),register _ _ _ _ _ (by omega)]
  intro same
  rw [same,Bool.xor_self] at e
  contradiction

private theorem collapse (r : Regular m p d) {x y : Tape}
    (a : d x = d y) (e : x 0 ≠ y 0) : ∀ u v, d u = d v := by
  have same {u v : Tape} (b : u 0 = v 0) : d u = d v :=
    r.tail_eq (i:=1) (fun _ lt _ => r.after a e lt)
      (fun i hi => by rwa [show i=0 by omega])
  intro u v
  cases ux : u 0 <;> cases vy : v 0 <;> cases xx : x 0 <;> cases yy : y 0 <;>
    first
    | exact same (ux.trans vy.symm)
    | exact (same (ux.trans xx.symm)).trans (a.trans (same (yy.trans vy.symm)))
    | exact (same (ux.trans yy.symm)).trans (a.symm.trans (same (xx.trans vy.symm)))
    | exact False.elim (e (xx.trans yy.symm))

/-- For every width, positive duration and integer displacement a total
block factor either forgets everything or keeps every bit. -/
theorem dichotomy (hp : 0<p) (loc : Local m d) (h : Determines m p s d) :
    (∀ x y, d x = d y) ∨ (∀ x y, d x = d y → Agree m x y) := by
  cases m with
  | zero => exact Or.inr fun _ _ _ _ h => nomatch h
  | succ m =>
    have r := h.regular (by omega) hp loc
    by_cases c : ∀ x y, d x = d y
    · exact Or.inl c
    right
    intro x y eq
    apply Classical.byContradiction
    intro ne
    obtain ⟨u,v,a,e⟩ := h.east hp loc (r.west eq ne)
    exact c (collapse r a e)

end Rule30.BlockTrace
