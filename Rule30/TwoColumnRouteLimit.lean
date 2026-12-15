import Rule30.TwoColumnRouteRefill

/-! A sharp bound from the two running labels, irrespective of total table size. -/
namespace Rule30.Two.Column.Path.Route
open Reach
open Ray (Table Label State)
variable {m : Nat} {p : Table m} {q r n z : Label m} {s : State m} {h : Nat}

def exchange (s : State m) : State m := ⟨s.pc,s.y,s.x⟩

def swapped (p : Table m) : Table m := fun c =>
  match p c with
  | .incX i => .incY i
  | .incY i => .incX i
  | .decX i j => .decY i j
  | .decY i j => .decX i j
  | .halt => .halt

theorem commutes (p : Table m) (s : State m) :
    step (swapped p) (exchange s)=exchange (step p s) := by
  simp only [step,swapped,exchange]
  cases p s.pc <;> simp <;> split <;> rfl

theorem swapped_run (p : Table m) (s : State m) (i : Nat) :
    stateAt (swapped p) (exchange s) i=exchange (stateAt p s i) := by
  unfold stateAt
  induction i generalizing s with
  | zero => rfl
  | succ i ih => rw [iterateSource,iterateSource,commutes,ih]

theorem mirror (a : Route p q r s h) : Route (swapped p) q r (exchange s) h := by
  have u (i : Nat) :
      stopped (swapped p) (stateAt (swapped p) (exchange s) i) ↔ stopped p (stateAt p s i) := by
    rw [swapped_run,stopped,stopped,swapped,exchange]
    cases p (stateAt p s i).pc <;> simp
  exact ⟨⟨(u _).mpr a.first.1,fun j l g => a.first.2 j l ((u j).mp g)⟩,
    by rw [swapped_run];exact a.last,a.separate,fun j l => by rw [swapped_run];exact a.visits j l⟩

def bound (t : Nat) := max (3*t+1) (t+2)

theorem lower (a : Route p q r s h) (d : p q=.decX n z) : h≤bound (max s.x s.y) := by
  unfold bound
  by_cases u : ∃ j, p r=.incX j
  · obtain ⟨_,g⟩ := u
    have := a.refill d g
    omega
  have g := a.charge d (fun i e => u ⟨i,e⟩)
  have := small p r s
  omega

theorem limit (a : Route p q r s h) : h≤bound (max s.x s.y) := by
  cases e : p q with
  | incX j =>
    have g := a.jumps (fun v w i k => by simp [step,i,k,e])
    unfold bound;omega
  | incY j =>
    have g := a.jumps (fun v w i k => by simp [step,i,k,e])
    unfold bound;omega
  | decX n z => exact a.lower e
  | decY n z =>
    have g := a.mirror.lower (n:=n) (z:=z) (by simp [swapped,e])
    simpa only [exchange,Nat.max_comm] using g
  | halt => exact False.elim (a.before (by simp [stopped,a.last,e]))

theorem triple {p : Table 2} {s : State 2} (g : First.atStep p s (h+1)) :
    ∃ q r, Route p q r s h := by
  let q := (stateAt p s h).pc
  let z := (stateAt p s (h+1)).pc
  have d : p z=.halt := g.1
  have v (i : Nat) (l : i≤h) : (stateAt p s i).pc≠z :=
    fun e => g.2 i (by omega) (show p (stateAt p s i).pc=.halt by rw [e,d])
  let third (x y : Fin 3) := if x≠0 ∧ y≠0 then (0:Fin 3) else if x≠1 ∧ y≠1 then 1 else 2
  have u : ∀ x y : Fin 3, x≠y → x≠third x y ∧ ∀ j, j≠y → j=x ∨ j=third x y := by
    unfold third
    decide
  obtain ⟨k,f⟩ := u q z (v h (by omega))
  exact ⟨q,third q z,g,rfl,k,fun i l => f _ (v i l)⟩

theorem cutoff (q : Label 2) (b : Nat) : complete q b (max (3*b) (b+3)) := by
  rintro p s _ ⟨v,u⟩ h a
  cases h with
  | zero => omega
  | succ h =>
    obtain ⟨_,_,r⟩ := triple a
    have k := r.limit
    unfold bound at k
    omega

end Rule30.Two.Column.Path.Route
