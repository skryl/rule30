import Rule30.RulerLogic

/-!
Two independent edits at the outputs of one gate affect a different
gate at the same logical location after any even number of visits.
In particular the pre-existing destination is identical in both copies.
-/
namespace Rule30.Ruler.Logic

variable {x y : Row} {j : Int} {P : Nat}

def delta (x y : Row) (j : Int) (t : Nat) :=
  frame x t (j-2) ^^ frame y t (j-2)

theorem step_delta (h : Rightmost x y (j-1)) (t : Nat) :
    delta x y j (t+1) = (delta x y j t ^^ !(frame x t j)) := by
  have a := front h t
  unfold delta
  rw [add,add]
  generalize frame x t = u at a ⊢
  generalize frame y t = v at a ⊢
  unfold frame
  simp only [run,step,localRule,Int.natCast_one,show j-2+1=j-1 by omega,
      show j-1-1=j-2 by omega,Int.sub_add_cancel,← a.2 j (by omega)]
  exact (show ∀ a b c d r : Bool, b ≠ d →
      ((a ^^ (b || r)) ^^ (c ^^ (d || r))) = ((a ^^ c) ^^ !r) by decide)
    _ _ _ _ _ a.1

theorem anti (reset : Rightmost (frame x P) x j) (t : Nat) :
    frame x (P+t) j = !(frame x t j) := by
  rw [add]
  exact (show ∀ b c : Bool, b ≠ c → b = !c by decide) _ _ (front reset t).1

theorem paired_delta (reset : Rightmost (frame x P) x j) (h : Rightmost x y (j-1))
    (t n : Nat) :
    (delta x y j (t+n) ^^ delta x y j (P+(t+n))) =
      ((delta x y j t ^^ delta x y j (P+t)) ^^ decide (n%2=1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc t,← Nat.add_assoc P,step_delta h,step_delta h,anti reset]
    have z : decide ((n+1)%2=1) = !(decide (n%2=1)) := by
      exact Bool.eq_iff_iff.mpr (by simp;omega)
    rw [z]
    exact (show ∀ a b c d r : Bool, (a ^^ b) = (d ^^ r) →
      ((a ^^ !c) ^^ (b ^^ !(!c))) = (d ^^ !r) by decide)
      _ _ _ _ _ ih

theorem repeats (reset : Rightmost (frame x P) x j) (even : P%2=0)
    (h : Rightmost x y (j-1)) (k : Nat) :
    delta x y j (P*(2*k)) = delta x y j 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    let t := P*(2*k)
    have a := paired_delta reset h t P
    rw [even,show decide (0=1) = false by decide,Bool.xor_false,
      Nat.add_comm t P] at a
    rw [Nat.mul_succ,Nat.mul_add,show P*(2*k)+P*2=P+(P+t) by unfold t; omega]
    rw [← ih]
    exact (show ∀ a b c : Bool, (a ^^ b) = (c ^^ a) → b=c by decide) _ _ _ a

theorem replicates (reset : Rightmost (frame x P) x j)
    (p : ∀ i > j, y i=x i) : Rightmost (frame y P) y j := by
  constructor
  · by_cases eq : y j=x j
    · have right (i : Int) (hi : j ≤ i) : y i=x i := by
        by_cases z : i=j
        · rw [z,eq]
        exact p _ (by omega)
      rw [same right _ _ (Int.le_refl _),eq]
      exact reset.1
    exact (show ∀ a b c d : Bool, a ≠ b → c ≠ d → d ≠ b → c ≠ a by decide)
      _ _ _ _ eq (front (x:=y) (y:=x) ⟨eq,p⟩ P).1 reset.1
  · intro i hi
    rw [same (a:=j+1) (fun k hk => p k (by omega)) _ _ (by omega),reset.2 _ hi,p _ hi]

theorem unchanged (reset : Rightmost (frame x P) x j) (k : Nat) :
    frame x (P*(2*k)) j = x j := by
  induction k with
  | zero => simp [origin]
  | succ k ih =>
    rw [Nat.mul_succ,Nat.mul_add,show P*(2*k)+P*2=P+(P+P*(2*k)) by omega,
      anti reset,anti reset,ih];simp

theorem pair_test (reset : Rightmost (frame x P) x j) (even : P%2=0)
    (b : Bool) (k : Nat) :
    let y := set x j b false
    let z := set x j b true
    let t := P*(2*k)
    frame y t j = b ∧ frame z t j = b ∧
    frame y t (j-1) ≠ frame z t (j-1) ∧
    frame y t (j-2) = frame z t (j-2) ∧
    (frame y (t+1) (j-2) ≠ frame z (t+1) (j-2) ↔ b = false) := by
  let y := set x j b false
  let z := set x j b true
  let t := P*(2*k)
  have restore (c : Bool) : Rightmost (frame (set x j b c) P) (set x j b c) j :=
    replicates reset (fun i hi => (writes _ _ _ _).2.2 _ (by omega) (by omega))
  have h : Rightmost y z (j-1) := by
    constructor
    · unfold y z
      rw [(writes _ _ _ _).2.1,(writes _ _ _ _).2.1]; decide
    · intro i hi
      simp [y,z,set,show i ≠ j-1 by omega]
  have yb : frame y t j = b := (unchanged (restore false) k).trans (writes _ _ _ _).1
  have zb : frame z t j = b := (unchanged (restore true) k).trans (writes _ _ _ _).1
  have clean : delta y z j t = false := by
    rw [repeats (restore false) even h k]
    simp [delta,origin,y,z,set,show j-2 ≠ j-1 by omega,show j-2 ≠ j by omega]
  refine ⟨yb,zb,(front h t).1,?_,?_⟩
  · exact (show ∀ a b : Bool, (a ^^ b)=false → a=b by decide) _ _ clean
  · have a := step_delta h t
    rw [clean,yb] at a
    exact (show ∀ u v w : Bool, (u ^^ v) = (false ^^ !w) → (u ≠ v ↔ w=false)
      by decide) _ _ _ a

def output (e : Engine) (i m : Nat) :=
  e.spacing i*m+atTap e i+wait (align e i)

theorem recurrent (e : Engine) (i m : Nat) (b : Bool) (k : Nat) :
    let j := e.fromSite i
    let w := frame e.x (output e i m)
    let y := set w j b false
    let z := set w j b true
    let t := e.spacing i*(2*k)
    frame y t j = b ∧ frame z t j = b ∧
    frame y t (j-1) ≠ frame z t (j-1) ∧
    frame y t (j-2) = frame z t (j-2) ∧
    (frame y (t+1) (j-2) ≠ frame z (t+1) (j-2) ↔ b = false) := by
  have edge : Rightmost (frame (frame e.x (output e i m)) (e.spacing i))
      (frame e.x (output e i m)) (e.fromSite i) := by
    rw [← add,Nat.add_comm]
    exact e.shift i _
  exact pair_test edge (by unfold Engine.spacing; omega) b k


theorem generated (e : Engine) (i m : Nat) :
    let j := e.fromSite i
    let s := output e i m
    let v := sample e i m
    frame e.x s (j-1) = update (align e i) e.flag (v j) (v (j-1)) ∧
    frame e.x s j = (v j ^^ change (align e i) e.flag) ∧
    frame e.x s j ≠ frame e.x (output e i (m+1)) j := by
  dsimp only
  have p := (loaded e i m).gate
  have r := (loaded e i (m+1)).gate
  unfold output
  rw [add e.x (_+atTap e i),add e.x (_+atTap e i)]
  refine ⟨p.1,p.2,?_⟩
  change frame (sample e i m) _ _ ≠ frame (sample e i (m+1)) _ _
  rw [p.2,r.2]
  simp only [ne_eq,Bool.xor_left_inj]
  have h := e.shift i (e.spacing i*m+atTap e i)
  unfold sample
  rw [Nat.mul_succ,show e.spacing i*m+e.spacing i+atTap e i =
    e.spacing i+(e.spacing i*m+atTap e i) by omega]
  exact Ne.symm h.1

/-- Compare the original trajectory with a single flip of its freshly
written target. The mask decides whether the later third-cell update
changes. Every other ordinary write has mask zero. -/
theorem single (e : Engine) (i m k : Nat) :
    let j := e.fromSite i
    let s := output e i m
    let y := Channel.flipAt (frame e.x s) (j-1)
    let t := e.spacing i*(2*k)
    frame e.x (s+t) (j-2) = frame y t (j-2) ∧
    (frame e.x (s+t+1) (j-2) ≠ frame y (t+1) (j-2) ↔ frame e.x s j = false) := by
  let j := e.fromSite i
  let s := output e i m
  let z := frame e.x s
  let y := Channel.flipAt z (j-1)
  let t := e.spacing i*(2*k)
  have edge : Rightmost (frame z (e.spacing i)) z j := by
    unfold z
    rw [← add,Nat.add_comm]
    exact e.shift i _
  have pair : Rightmost z y (j-1) := by
    constructor
    · simp [y,Channel.flipAt]
    · intro a ha
      simp [y,Channel.flipAt,show a ≠ j-1 by omega]
  have clean : delta z y j t = false := by
    rw [repeats edge (by unfold Engine.spacing;omega) pair k]
    simp [delta,y,Channel.flipAt,origin,show j-2 ≠ j-1 by omega]
  change frame e.x (s+t) (j-2) = frame y t (j-2) ∧
    (frame e.x (s+t+1) (j-2) ≠ frame y (t+1) (j-2) ↔ z j = false)
  rw [Nat.add_assoc,add e.x s,add e.x s]
  constructor
  · exact (show ∀ a b : Bool, (a ^^ b)=false → a=b by decide) _ _ clean
  · have a := step_delta pair t
    rw [clean,unchanged edge k] at a
    exact (show ∀ u v w : Bool, (u ^^ v) = (false ^^ !w) → (u ≠ v ↔ w=false)
      by decide) _ _ _ a

end Rule30.Ruler.Logic
