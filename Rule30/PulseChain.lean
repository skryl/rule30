import Rule30.Pulse

/-!
Compose any finite number of arbitrary-width conditional toggles.
Successive stages use disjoint raw control cells. Each output is the
incoming bit of the next stage. All operands and the initial incoming
bit are present on a single initial row with zero tails.
-/
namespace Rule30.Pulse.Chain
open Rule30.Pulse

/-- An independent target plus any number of independent inhibit bits. -/
structure Stage where
  target : Bool
  controls : List Bool

def Stage.allow (s : Stage) : Bool := enabled s.controls.get

def Stage.act (s : Stage) (input : Bool) : Bool := s.target ^^ (s.allow && input)

/-- Lists are in spatial order, so the rightmost operation fires first. -/
def value (stages : List Stage) (input : Bool) : Bool :=
  stages.foldr Stage.act input

def Stage.upper (s : Stage) : Nat := 2*s.controls.length-1

def Stage.wait (s : Stage) (m : Nat) : Nat := time s.upper m 0

def Stage.span (s : Stage) (m : Nat) : Nat := 2*s.wait m

theorem Stage.fits (s : Stage) (m : Nat) : s.upper < s.span m := wide s.upper m

/-- The old left region is copied to the left of the current operands. -/
def Stage.operand (s : Stage) (left : Row) : Row :=
  raw (fun j => if j = 0 then s.target else left j) s.controls.get

def seed (left : Row) (m : Nat) : List Stage → Bool → Row
  | [], b => fun i => if i < 0 then left i else decide (i = 0) && b
  | s::ss, b =>
    let d := (s.span m : Int)
    let more := seed (fun k => s.operand left (k+d)) (m+s.span m) ss b
    fun j => more (j-d)

def ticks (m : Nat) : List Stage → Nat
  | [] => 0
  | s::ss => ticks (m+s.span m) ss + s.wait m

/-- Only the list of widths affects the layout or the firing times. -/
def width (m : Nat) : List Stage → Nat
  | [] => 0
  | s::ss => s.span m + width (m+s.span m) ss

theorem spacing (m : Nat) (ss : List Stage) : width m ss = 2*ticks m ss := by
  induction ss generalizing m with
  | nil => rfl
  | cons s ss ih =>
    rw [width,ticks,ih,Stage.span]
    omega

theorem left_side (left : Row) (m : Nat) (ss : List Stage) (b : Bool)
    (j : Int) (hj : j < 0) : seed left m ss b j = left j := by
  induction ss generalizing left m j with
  | nil => simp [seed,hj]
  | cons s ss ih =>
    simp only [seed]
    rw [ih _ _ _ (by omega), Int.sub_add_cancel,Stage.operand,raw,if_pos (by omega),
      if_neg (by omega)]

theorem finite (m : Nat) (ss : List Stage) (b : Bool) (j : Int)
    (outside : j < 0 ∨ (width m ss:Int) < j) : seed (fun _ => false) m ss b j = false := by
  rcases outside with a|a
  · exact left_side _ _ _ _ _ a
  suffices ∀ l : Row, seed l m ss b j = false from this _
  induction ss generalizing m j with
  | nil =>
    intro l
    simp [seed,show ¬ j < 0 by rw [width] at a;omega,
          show j ≠ 0 by rw [width] at a;omega]
  | cons s ss ih =>
    intro l
    rw [width] at a
    simp only [seed]
    rw [ih _ _ (by omega)]

theorem stage_cells (left : Row) (m : Nat) (s : Stage) (ss : List Stage) (b : Bool)
    (j : Int) (hj : j < s.span m) :
    seed left m (s::ss) b j = s.operand left j := by
  simp only [seed]
  rw [left_side _ _ _ _ _ (by omega), Int.sub_add_cancel]

theorem target_site (left : Row) (m : Nat) (s : Stage) (ss : List Stage) (b : Bool) :
    seed left m (s::ss) b 0 = s.target := by
  have := s.fits m
  rw [stage_cells _ _ _ _ _ _ (by omega)]
  simp [Stage.operand,raw]

theorem control_site (left : Row) (m : Nat) (s : Stage) (ss : List Stage) (b : Bool)
    (i : Fin s.controls.length) :
    seed left m (s::ss) b (2*(i.val:Int)+1) = s.controls.get i := by
  have := s.fits m
  unfold Stage.upper at this
  rw [stage_cells _ _ _ _ _ _ (by omega), Stage.operand, raw_site]

theorem input_site (left : Row) (m : Nat) (ss : List Stage) (b : Bool) :
    seed left m ss b (width m ss) = b := by
  induction ss generalizing left m with
  | nil => simp [seed,width]
  | cons s ss ih =>
    simp only [width,seed,Int.natCast_add]
    rw [show (s.span m:Int) + ↑(width (m+s.span m) ss)-s.span m = width (m+s.span m) ss by omega,ih]

private theorem translate (x : Row) (d : Int) (t : Nat) (i : Int) :
    run (fun j => x (j-d)) t i = run x t (i-d) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    simp only [run,step,ih]
    congr 2 <;> omega

private theorem glue {x y : Row} {m t : Nat} (a : Nat) (i : Int) (lo : -(m:Int) ≤ i)
    (hi : i ≤ 0) (eq : ∀ j, -(m:Int) ≤ j → j ≤ 2*(a:Int) → cell x t j = y j) :
    cell x (t+a) i = cell y a i := by
  rw [cell,cell,run_add,show i+↑(t+a:Nat) = i+(a:Int)+t by omega]
  have h : run (run x t) a (i+(a:Int)+t) = run (fun j => y (j-t)) a (i+(a:Int)+t) :=
    light_cone (fun j jl jh => by
      have e := eq (j-t) (by omega) (by omega)
      rwa [cell,Int.sub_add_cancel] at e)
  rw [h,translate,Int.add_sub_cancel]

def standalone (left : Row) (m : Nat) (s : Stage) (p : Bool) : Row :=
  install (s.operand left) (s.wait m) p

private theorem once (left : Row) (m : Nat) (s : Stage) (p : Bool)
    (j : Int) (lo : -(m:Int) ≤ j) (hi : j ≤ 0) :
    cell (standalone left m s p) (s.wait m) j =
      if j = 0 then s.act p else left j := by
  let l (i : Int) := if i = 0 then s.target else left i
  by_cases e : j = 0
  · subst j
    have v := controlled l s.controls.get m (fun _ => p) (n:=0) (N:=1) (by decide)
    simpa [cell,standalone,Stage.operand,Stage.wait,Stage.upper,Stage.act,Stage.allow,
      l,code,parity] using v
  have v := preserved (raw_input l s.controls.get) m (fun _ => p) (n:=0) (N:=1) (by decide)
    j lo (by omega)
  rw [show raw l s.controls.get j = left j by rw [raw,if_pos hi];simp [l,e]] at v
  simpa [standalone,Stage.operand,Stage.wait,Stage.upper,l,code,e] using v

/-- The stage to the right finishes with the exact raw command bit required
on the left. Every site in the next light cone has its prescribed value. -/
theorem compute (left : Row) (m : Nat) (ss : List Stage) (b : Bool)
    (j : Int) (lo : -(m:Int) ≤ j) (hi : j ≤ 0) :
    cell (seed left m ss b) (ticks m ss) j =
      if j = 0 then value ss b else left j := by
  induction ss generalizing left m j with
  | nil =>
    simp only [ticks,start,seed]
    by_cases e : j = 0
    · subst j; simp [value]
    rw [if_pos (by omega),if_neg e]
  | cons s ss ih =>
    rw [ticks]
    have eq (k : Int) (lk : -(m:Int) ≤ k) (hk : k ≤ 2*(s.wait m:Int)) :
        cell (seed left m (s::ss) b) (ticks (m+s.span m) ss) k =
        standalone left m s (value ss b) k := by
      have span : (s.span m:Int) = 2*(s.wait m:Int) := by simp [Stage.span]
      have prev := ih (fun i => s.operand left (i+s.span m)) (m+s.span m) (k-s.span m)
        (by omega) (by omega)
      simp only [cell,Int.sub_add_cancel] at prev
      rw [seed,cell,translate,show k+↑(ticks (m+s.span m) ss)-↑(s.span m) =
        k-↑(s.span m)+↑(ticks (m+s.span m) ss) by omega, prev, standalone,install]
      split <;> split <;> first | rfl | omega
    rw [glue (s.wait m) j lo hi eq,once left m s _ j lo hi]
    rfl

theorem result (ss : List Stage) (b : Bool) :
    run (seed (fun _ => false) 0 ss b) (ticks 0 ss) (ticks 0 ss) = value ss b := by
  simpa [cell] using compute (fun _ => false) 0 ss b 0 (by decide) (by decide)

/-- Every intermediate answer is a single physical site in the original
orbit. In space the sites for the stages are ordered from left to right.
In time the answers arrive from right to left. -/
theorem checkpoint (left : Row) (m : Nat) (xs ys : List Stage) (b : Bool) :
    let i := width m xs
    let t := ticks (m+i) ys
    run (seed left m (xs++ys) b) t (i+t:Int) = value ys b := by
  induction xs generalizing m left with
  | nil =>
    simpa [cell,width] using compute left m ys b 0 (by omega) (by omega)
  | cons s xs ih =>
    let more (i : Int) := s.operand left (i+s.span m)
    have eq := ih more (m+s.span m)
    dsimp only [width,List.cons_append] at eq ⊢
    rw [← Nat.add_assoc,seed,translate,
      show (↑(s.span m + width (m+s.span m) xs):Int)+
        ↑(ticks (m+s.span m+width (m+s.span m) xs) ys)-s.span m =
        ↑(width (m+s.span m) xs)+↑(ticks (m+s.span m+width (m+s.span m) xs) ys) by omega]
    exact eq

/-- A binary operation on a fresh bit and the running bit takes exactly one
stage. The two physical input cells are each unary functions of the fresh
bit, so neither can depend on any earlier result or another operand. -/
def binary (f : Bool → Bool → Bool) (x : Bool) : Stage :=
  ⟨f x false,[f x false == f x true]⟩

theorem binary_spec (f : Bool → Bool → Bool) (x y : Bool) : (binary f x).act y = f x y := by
  cases y <;> cases h : f x false <;> cases g : f x true <;>
    simp [binary,Stage.act,Stage.allow,enabled,h,g] <;> decide

abbrev Instruction := (Bool → Bool → Bool) × Bool

def scan (ops : List Instruction) (b : Bool) :=
  ops.foldr (fun q v => q.1 q.2 v) b

def assemble (ops : List Instruction) := ops.map (fun q => binary q.1 q.2)

theorem scan_spec (ops : List Instruction) (b : Bool) : value (assemble ops) b = scan ops b := by
  induction ops with
  | nil => rfl
  | cons q ops ih =>
    simp only [value,assemble,scan,List.map_cons,List.foldr_cons,binary_spec] at ih ⊢
    exact congrArg (q.1 q.2) ih

theorem programmed (xs ys : List Instruction) (b : Bool) :
    let i := width 0 (assemble xs)
    let t := ticks i (assemble ys)
    run (seed (fun _ => false) 0 (assemble (xs++ys)) b) t (i+t:Int) = scan ys b := by
  have hit := checkpoint (fun _ => false) 0 (assemble xs) (assemble ys) b
  simp only [Nat.zero_add,scan_spec] at hit
  simpa [assemble] using hit

end Rule30.Pulse.Chain
