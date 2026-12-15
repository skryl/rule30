import Rule30.TwoSixValvePipeCycle

/-!
The initial synchronizer compares the live input rays in parallel
until the first match. It then arms one phase latch per tick.
No absolute date is needed to launch or resume an instruction.
-/
namespace Rule30.Two.Six.Valve.Pipe
open Ray.Field (Board Calibrated)
open Ray (Table)
open Rail (tape)

def sync (s : Board) (w : List Bool) (t : Nat) :=
  decide (∀ j : Fin w.length, input s t j.val=w[j.val])

def Start (s : Board) (w : List Bool) (a : Nat) :=
  sync s w a=true ∧ ∀ k<a, sync s w k=false

theorem Start.unique {s : Board} {w : List Bool} {a b : Nat}
    (h : Start s w a) (g : Start s w b) : a=b := by
  rcases Nat.lt_trichotomy a b with l|l|l
  · exact False.elim (Bool.noConfusion (h.1.symm.trans (g.2 _ l)))
  · exact l
  exact False.elim (Bool.noConfusion (g.1.symm.trans (h.2 _ l)))

theorem startup (w : List Bool) : Start (install w) w (before w) := by
  obtain ⟨u,g⟩ := loaded w
  constructor
  · rw [sync,decide_eq_true_eq]
    intro j
    rw [read (calibrated _)]
    exact g _ j.isLt
  intro k l
  apply Bool.eq_false_iff.mpr
  intro x
  rw [sync,decide_eq_true_eq] at x
  have e : before w=k := by
    apply (calibrated w).rays.unique (Nat.lt_trans l u)
    intro j a
    simp only [Transit.Front.sample,Nat.pow_zero,Nat.one_mul,Nat.zero_add,tape,
      List.getElem?_eq_getElem a,Option.getD_some]
    exact x ⟨j,a⟩
  omega

variable {m : Nat} (p : Table m) (c : Ray.State m)

def prime (s : Board) (w : List Bool) (a : Nat) : Unit m :=
  ⟨station s (w.length-3) a,c.pc,c.pc.val+1,c.x+c.y+1⟩

theorem initial :
    prime c (source p c) (Log.input p c) (Valve.before (Log.input p c))=unit p c 0 := by
  have g := (Finite.record p c 0).2.2.2
  change (Finite.initial c).2.length=c.x+c.y+1 at g
  have j : (Log.input p c).length-3=Grid.frontier c 0 := by
    simp only [Log.input,Log.size,Log.header_length,Log.raw,Log.labels,List.length_append,
      List.length_replicate,g,Grid.frontier,Grid.count,Log.address,Grid.initialCount,
      Grid.initialWidth,show (Finite.initial c).1=c.pc from rfl]
    omega
  simp only [prime,unit,checkpoint,j,(Grid.layout p c 0).1,(Grid.layout p c 0).2,
    Grid.count,Grid.initialCount,Nat.add_zero,Nat.add_sub_cancel]
  rfl

theorem program :
    Ray.ROM.decode (input (source p c) (Valve.before (Log.input p c))) m=p := by
  have h : input (source p c) (Valve.before (Log.input p c))=
      (Valve.boot (Log.input p c)).read := funext (read (Valve.calibrated _) _)
  rw [h]
  exact (Valve.live p c).table

inductive Reach (s : Board) (w : List Bool) : Nat → Unit m → Prop where
  | begin {a : Nat} : Start s w a → Reach s w 0 (prime c s w a)
  | next {i : Nat} {u v : Unit m} :
      Reach s w i u → Dispatch s p u v → Reach s w (i+1) v

theorem reachable (n : Nat) :
    Reach p c (source p c) (Log.input p c) n (unit p c n) := by
  induction n with
  | zero =>
    rw [←initial]
    exact .begin (startup _)
  | succ n ih => exact .next ih (step p c n)

theorem actual (n : Nat) (u : Unit m) :
    Reach p c (source p c) (Log.input p c) n u ↔ u=unit p c n := by
  constructor
  · intro h
    induction h with
    | begin h =>
      rw [h.unique (startup _)]
      exact initial p c
    | next _ g ih =>
      rw [ih] at g
      exact (deterministic p c _ _).mp g
  intro e
  rw [e]
  exact reachable p c n

end Rule30.Two.Six.Valve.Pipe
