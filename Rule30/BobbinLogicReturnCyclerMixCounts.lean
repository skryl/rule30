import Rule30.BobbinLogicReturnCyclerMixRun

/-! At positive B count, the two live counts distinguish both the
most recent command and the two earlier counts. This is a property
of the resulting high residues, with no claim of a built-in decoder. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Mix
set_option Elab.async false

def counts (w : List Bool) :=
  ((w.filter (·==false)).length,(w.filter (·==true)).length)

def changeBy : Bool → Nat × Nat → Nat × Nat
  | false,(a,b) => (a+b+1,a+2*b+1)
  | true,(a,b)  => (a+2*b+1,a+b+1)

theorem applyCounts (b : Bool) (w : List Bool) :
    counts (applyTo b w) =
      if b then (w.length+(counts w).2,w.length)
      else (w.length,w.length+(counts w).2) := by
  induction w with
  | nil => cases b <;> rfl
  | cons x w ih =>
    cases x <;> cases b <;>
      simp [counts,applyTo,emit] at ih ⊢ <;> omega

theorem lengthCounts (w : List Bool) : w.length = (counts w).1+(counts w).2 := by
  induction w with
  | nil => rfl
  | cons x w ih => cases x <;> simp [counts] at ih ⊢ <;> omega

theorem next (b : Bool) (w : List Bool) :
    counts (step b w)=changeBy b (counts w) := by
  have h := applyCounts b w
  have k := lengthCounts w
  cases b <;> simp [counts,step,changeBy] at h k ⊢ <;> omega

theorem read (w : List Bool) :
    readCount w=(counts w).1+2*(counts w).2 := by
  have h := lengthCounts w
  unfold readCount
  change w.length+(counts w).2=_
  omega

def previous (c : Nat × Nat) : Bool × (Nat × Nat) :=
  if c.1 > c.2 then (true,c.2-(c.1-c.2)-1,c.1-c.2)
  else (false,c.1-(c.2-c.1)-1,c.2-c.1)

theorem recover (b : Bool) (w : List Bool) (h : 0<(counts w).2) :
    previous (counts (step b w))=(b,counts w) := by
  rw [next]
  generalize counts w=p at h ⊢
  rcases p with ⟨a,c⟩
  cases b <;> simp only [changeBy,previous] <;> split <;> simp <;> omega

theorem live (bs w : List Bool) (h : w≠[]) :
    0<(counts (execute bs w)).2 := by
  cases bs with
  | nil =>
    rw [execute,applyCounts]
    have : 0<w.length := by cases w <;> simp_all
    simp only [Bool.false_eq_true,↓reduceIte]
    omega
  | cons b bs =>
    rw [execute,next]
    cases b <;> simp [changeBy]

def size (pair : Nat × Nat) := pair.1+pair.2

theorem gain (bs w : List Bool) :
    size (counts (execute [] w))+bs.length ≤ size (counts (execute bs w)) := by
  induction bs with
  | nil => exact Nat.le_refl _
  | cons b bs ih =>
    change size (counts (execute [] w))+bs.length.succ ≤ size (counts (step b (execute bs w)))
    rw [next]
    cases b <;> simp only [changeBy,size] at ih ⊢ <;> omega

theorem distinct {xs ys w : List Bool} (h : w≠[])
    (e : counts (execute xs w)=counts (execute ys w)) :
    xs=ys := by
  induction xs generalizing ys with
  | nil =>
    have g := gain ys w
    rw [e] at g
    have l : ys.length=0 := by omega
    cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil =>
      have g := gain (x::xs) w
      rw [e,List.length_cons] at g
      omega
    | cons y ys =>
      have k := congrArg previous e
      rw [execute,execute,recover x _ (live xs w h),recover y _ (live ys w h)] at k
      have a : x=y := congrArg Prod.fst k
      have b : xs=ys := ih (congrArg Prod.snd k)
      rw [a,b]

/-- Distinct letters disagree on high number 30, before either can end. -/
theorem left (a b : Bool) (u v : Tape)
    (h : letter a ++ u=letter b ++ v) : a=b := by
  have z := congrArg (List.take 30) h
  have k (x : Bool) (w : Tape) :
      (letter x ++ w).take 30=(letter x).take 30 := by cases x <;> rfl
  rw [k,k] at z
  cases a <;> cases b
  · rfl
  · exact False.elim ((show (letter false).take 30 ≠ (letter true).take 30 from by decide) z)
  · exact False.elim ((show (letter true).take 30 ≠ (letter false).take 30 from by decide) z)
  · rfl

theorem decode {w v : List Bool} (e : bank w=bank v) : w=v := by
  induction w generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons x xs => cases x <;> contradiction
  | cons x xs ih =>
    cases v with
    | nil => cases x <;> contradiction
    | cons y ys =>
      change letter x++bank xs=letter y++bank ys at e
      have a := left x y _ _ e
      subst y
      exact congrArg (List.cons x) (ih (List.append_cancel_left e))

/-- Even when the full histories differ in length, each command string
yields a different final binary-source register on the same initial word. -/
theorem archive {xs ys w : List Bool} (v : Tape) (h : w≠[]) :
    let a := input xs w v
    let b := input ys w v
    Fifo.read a (stamp a (87*(xs.length+1)))=Fifo.read b (stamp b (87*(ys.length+1))) → xs=ys := by
  dsimp only
  rw [binary,binary]
  intro e
  have d := List.append_cancel_left (congrArg State.ones e)
  exact distinct h (congrArg counts (decode d))

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Mix
