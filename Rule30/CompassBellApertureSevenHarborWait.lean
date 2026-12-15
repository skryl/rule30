import Rule30.CompassBellApertureSevenHarborRun

/-!
Any number of waiting ticks, followed by a single input command
and eight more ticks before the recurrent machine starts. The
initial finite right word is the same for both inputs.
-/
namespace Rule30.Watched.Control.Seven.Edge.Harbor

def coast : Nat → Rail → Rail
  | 0,r => r
  | n+1,r => shove (coast n r) true

def backing (b : Bool) := shove (coast 8 (rail 0)) b
def data (n : Nat) := (List.range n).map (fun i => decide (i%2=1))
def stripe (n : Nat) := Watched.pack (data n)
def delay (b : Bool) (n : Nat) := build (coast n (backing b)) (stripe (21+n))

def Striped (x n : Nat) := ∀ i<n,x.testBit i=decide (i%2=1)

variable {n x y : Nat}

theorem striped (n : Nat) : Striped (stripe n) n := by
  intro i h
  rw [stripe,pack_bit,data,List.getElem?_map,List.getElem?_range h]
  rfl

theorem Striped.step (h : Striped x (n+1)) : Striped (tick true x) n := by
  intro i u
  cases i with
  | zero => rw [tick_zero,h _ (by omega),h _ (by omega)];rfl
  | succ i =>
    rw [tick_next,h _ (by omega),h _ (by omega),h _ (by omega)]
    rcases (show i%2=0 ∨ i%2=1 by omega) with q|q
    · rw [q,show (i+1)%2=1 by omega,show (i+2)%2=0 by omega];rfl
    rw [q,show (i+1)%2=0 by omega,show (i+2)%2=1 by omega];rfl

theorem roll (n x : Nat) (r : Rail) (j : Nat) (h : j≤n) :
    run (build (coast n r) x) j=build (coast (n-j) r) (high j x) := by
  induction n generalizing j x with
  | zero => rw [show j=0 by omega];rfl
  | succ n ih =>
    cases j with
    | zero => rfl
    | succ j =>
      rw [show j+1=1+j by omega,run_add,coast,run,run,Control.one _ _ _ (by simp),
        ih _ _ (by omega),show 1+j=j+1 by omega,Nat.succ_sub_succ_eq_sub,high]

theorem moveMatch (j : Nat) (h : Match x y (n+j)) :
    Match (high j x) (high j y) n := by
  induction j generalizing x y with
  | zero => exact h
  | succ j ih => exact ih (h.tick true)

theorem wait {r : Rail} (h : Striped x (21+n)) :
    Striped (high n x) 21 ∧ run (build (coast n r) x) n=build r (high n x) ∧
      ∀ j<n, ¬detector.fires (run (build (coast n r) x) j) := by
  induction n generalizing x with
  | zero => exact ⟨h,rfl,by intro j k;omega⟩
  | succ n ih =>
    obtain ⟨p,q,m⟩ := ih h.step
    refine ⟨p,by rw [roll _ _ _ _ (Nat.le_refl _),Nat.sub_self];rfl,?_⟩
    intro j u a
    cases j with
    | zero =>
      have d := (word _).mp a
      exact Bool.false_ne_true ((h 2 (by omega)).symm.trans d.2.2.2.2.2)
    | succ j =>
      rw [show j+1=1+j by omega,run_add,coast,run,run,Control.one _ _ _ (by simp)] at a
      exact m _ (by omega) a

end Rule30.Watched.Control.Seven.Edge.Harbor
