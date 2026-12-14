import Rule30.DualWrites

/-!
Two ordinary orbits can differ on just the two command positions in
the whole observed prefix at any chosen stage. The changed seed uses
a finite patch. The new register determines every subsequent update.
-/
namespace Rule30.Twin.Dual
open RingScan

def seedAt (p : Program) (s : Pair) (k : Nat) (t : Pair) :=
  steps (set (stage p s k) (address k) t) (6*k)

variable (p : Program) (s : Pair) (k : Nat) (t : Pair)

theorem bounded (i : Nat) (off : i<address k+12 ∨ address k+32+12*k<i) :
    seedAt p s k t i=input p s i := by
  have a : steps (stage p s k) (6*k)=input p s := cancel _ _
  conv => rhs;rw [← a]
  exact local_steps _ _ (fun _ _ _ => untouched _ _ _ _ (by omega) (by omega))

theorem retains (i r : Nat) (h : i<address k+12) :
    atTime (seedAt p s k t) r i=atTime (input p s) r i := by
  rw [run_eq,run_eq]
  exact local_steps _ _ (fun _ _ _ => bounded _ _ _ _ _ (.inl (by omega)))

theorem localized (h i : Nat) (a : i<width h (6*k)) :
    atTime (seedAt p s k t) (tick h k) i=set (view p s h k) (address k) t i := by
  rw [tick,observed _ _ _ _ a,seedAt,reverse_cancel,set,set,seen _ _ _ _ _ a]

theorem continuation (n : Nat) :
    Entry (passes (seedAt p s k t) (6*(k+n))) (address (k+n))
      (eval (shift p k) t n) (stream (shift p (k+n))) := by
  induction n with
  | zero =>
    rw [Nat.add_zero,seedAt,reverse_cancel]
    exact (invariant p s k).write t
  | succ n ih =>
    rw [shifted] at ih
    rw [← Nat.add_assoc,step_at,eval,Nat.mul_succ,passes_add,shift,← action (p (k+n))]
    exact ih.transfer

theorem future (h n : Nat) :
    let j := k+n
    let y := atTime (seedAt p s k t) (tick h j)
    ports y (address j)=eval (shift p k) t n ∧
    (∀ i<30, y (address j+40+i)=word (compile (p j)) i) := by
  have a := continuation p s k t n
  rw [shifted] at a
  have b : address (k+n)+110≤width h (6*(k+n)) := room _ _ 0
  dsimp only
  refine ⟨(read_ports (n:=width h (6*(k+n))) (by omega) (observed _ _ _)).trans a.read,?_⟩
  intro i hi
  rw [tick,observed _ _ _ _ (by omega)]
  exact a.data i hi

end Rule30.Twin.Dual
