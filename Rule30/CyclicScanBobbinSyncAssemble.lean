import Rule30.CyclicScanBobbinSyncModule

/-! Pad short branches with AND(x,x), preserving their regenerated carrier while keeping the total charge independent of x. The output stage has a constant two-sweep charge of 135 before the final emission. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Circuit.Sync
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

variable {ι : Type}

def single (p : Input ι) : Module ι := ⟨signal 0 p,0⟩

def build : Nat → Formula ι → Module ι
  | 0,.input p => single p
  | 0,.node _ _ _ => staticRow 0 []
  | n+1,.input p => gate (4*n) .both (build n (.input p)) (build n (.input p))
  | n+1,.node g a b => gate (4*n) g (build n a) (build n b)

theorem assembled (n : Nat) (g : Formula ι) (h : g.depth≤n) :
    Good (4*n) (build n g) (fun σ => pulse (g.value σ)) := by
  induction n generalizing g with
  | zero =>
    cases g with
    | input p => exact fun σ => ⟨signal.produces σ 0 p,rfl⟩
    | node g a b => simp [Formula.depth] at h
  | succ n ih =>
    rw [Nat.mul_succ]
    cases g with
    | input p =>
      rw [build]
      have u := ih (.input p) (Nat.zero_le _)
      have a := transformed u u .both
      have e (z : Bool) : Gate.both.result z z=z := by cases z <;> rfl
      simp only [e] at a
      exact a
    | node g a b =>
      rw [Formula.depth] at h
      rw [build]
      exact transformed (ih a (by omega)) (ih b (by omega)) g

def last (n : Nat) (m : Module ι) : Module ι :=
  extra (join n m m Gate.both.plan) 135

theorem finish {n : Nat} {m : Module ι} {f : (ι → Bool) → Bool}
    (h : Good n m (fun σ => pulse (f σ))) :
    Good (n+2) (last n m) (fun σ => interim (f σ) (f σ)) := by
  apply (connected h h Gate.both.plan).continue 2 135
  intro σ
  have a : Runs 1 (Gate.both.apply (pulse (f σ)) (pulse (f σ))) (pattern (f σ) (f σ)) :=
    Runs.step (Gate.both.starts (f σ) (f σ))
  refine ⟨a.chain (Runs.step (blend _ _)),?_⟩
  generalize f σ=b
  cases b <;> decide +kernel

def outlet (n : Nat) (r : Digit) (m : Module ι) : Module ι :=
  couple (couple (staticRow (n+2) (shell r)) (last n m)) (staticRow (n+2) (close r))

theorem output {n : Nat} {m : Module ι} {f : (ι → Bool) → Bool}
    (h : Good n m (fun σ => pulse (f σ))) (r : Digit) :
    Good (n+2) (outlet n r m) (fun σ => ready r (f σ)) :=
  ((constant _ _).couple (finish h)).couple (constant _ _)

def stack (n : Nat) (r : Digit) : Program ι → Module ι
  | [] => staticRow (4*n+2) []
  | g::gs => couple (outlet (4*n) r (build n g)) (stack n (r+1) gs)

theorem stacked (n : Nat) (r : Digit) (gs : Program ι) (h : depth gs≤n) :
    Good (4*n+2) (stack n r gs) (fun σ => pending r (evaluate σ gs)) := by
  induction gs generalizing r with
  | nil => exact constant _ _
  | cons g gs ih =>
    rw [depth] at h
    exact (output (assembled n g (by omega)) r).couple (ih _ (by omega))

def panel (gs : Program ι) : Module ι :=
  couple (stack (depth gs) 0 gs) (staticRow (4*depth gs+2) (List.replicate (gs.length%5) 3))

theorem installed (gs : Program ι) :
    Good (4*depth gs+2) (panel gs) (fun σ =>
      pending 0 (evaluate σ gs) ++ List.replicate (gs.length%5) 3) :=
  (stacked _ _ gs (Nat.le_refl _)).couple (constant _ _)

end Rule30.ForwardLoom.Bobbin.Fifo.Circuit.Sync
