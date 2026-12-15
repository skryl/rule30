import Rule30.HiddenTileCurtainLimit

/-!
Any stream of comparisons, with arbitrary lengths and thresholds.
The west of this input is a supplied stream. No assumption that
it is a finite perturbation of a fixed background is made here.
-/
namespace Rule30.HiddenTile.Curtain.Stream
open Restart (Matches gap)

def State (s : Program) (x : Row) := Matches x (material s) (extent s)
def done (s : Program) := (s 0).reports
def delay (s : Program) := time (s 0).threshold (s 0).word.length+gap (extent (next s))
def atQuery (s : Program) (n : Nat) : Program := fun i => s (n+i)
def elapsed (s : Program) : Nat → Nat
  | 0 => 0
  | n+1 => delay s+elapsed (next s) n

variable {s : Program} {x : Row} {m n : Nat}

theorem positive (s : Program) : 0<delay s := by unfold delay gap;omega

theorem prepared (h : State s x) :
    Ready x (s 0).threshold (s 0).word (extent (next s)) (material (next s)) := by
  rw [State,unfoldRow] at h
  exact h

theorem valid (s : Program) : Quiet (material s) (extent s) := by
  rw [unfoldRow]
  exact quiet _ _ _ _

theorem advance (a : State s x) (h : ¬done s) :
    State (next s) (run x (delay s)) ∧ ∀ u, u<delay s → ¬detector.fires (run x u) := by
  have e : (s 0).threshold≤(s 0).word.count true := Nat.le_of_not_lt h
  exact ⟨(prepared a).restart e,fun _ hu => (prepared a).hold e (valid _) hu⟩

def machine : Simulation next done detector where
  Rel := State
  finish := fun h e => ⟨_,(prepared h).high.hit e⟩
  advance := fun h e => ⟨_,positive _,advance h e⟩

theorem zero (s : Program) : atQuery s 0=s := by funext i;simp [atQuery]

theorem succ (s : Program) (m : Nat) : atQuery s (m+1)=atQuery (next s) m := by
  funext i
  rw [atQuery,atQuery,next,show m+1+i=m+i+1 by omega]

theorem iter (s : Program) (m : Nat) : iterateSource next s m=atQuery s m := by
  induction m generalizing s with
  | zero => exact (zero s).symm
  | succ m ih => rw [iterateSource,succ,ih]

theorem detects (h : State s x) : detector.eventually x ↔ ∃ j, (s j).reports := by
  rw [←machine.correct h,Halts]
  simp only [iter,done,atQuery,Nat.add_zero]

theorem installed (s : Program) : State s (material s) := fun _ _ => rfl

theorem correct (s : Program) : detector.eventually (material s) ↔ ∃ j, (s j).reports :=
  detects (installed s)

theorem arrived (a : State s x) (h : ∀ j, j<n → ¬(s j).reports) :
    State (atQuery s n) (run x (elapsed s n)) ∧
      ∀ u, u<elapsed s n → ¬detector.fires (run x u) := by
  induction n generalizing s x with
  | zero =>
    rw [zero,elapsed,run]
    exact ⟨a,by intro _ e;omega⟩
  | succ n ih =>
    obtain ⟨f,g⟩ := advance a (h 0 (by omega))
    obtain ⟨b,c⟩ := ih f (fun i hi => h (i+1) (by omega))
    rw [succ,elapsed,run_add]
    refine ⟨b,?_⟩
    intro u hu
    by_cases l : u<delay s
    · exact g u l
    have e := c (u-delay s) (by omega)
    rwa [←run_add,Nat.add_sub_of_le (by omega : delay s≤u)] at e

theorem arrivalTime (a : State s x) (h : ∀ j, j<n → ¬(s j).reports) (e : (s n).reports) :
    firstAt x (elapsed s n+arrival (s n).word) := by
  have z := arrived a h
  rw [resume z.2]
  refine ⟨_,rfl,?_⟩
  have p := (prepared z.1).high
  rw [atQuery,Nat.add_zero] at p
  exact ⟨p.hit e,fun _ f => Nat.le_of_not_gt fun l => p.early e l f⟩

theorem strict (s : Program) (h : m<n) : elapsed s m<elapsed s n := by
  induction m generalizing n s with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      have := positive s
      rw [elapsed,elapsed];omega
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [elapsed,elapsed]
      exact Nat.add_lt_add_left (ih (next s) (by omega)) _

end Rule30.HiddenTile.Curtain.Stream
