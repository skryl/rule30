import Rule30.TwoSixValveGridTime

/-!
Absolute, pairwise disjoint windows containing every checkpoint,
and the permanent residue of every earlier alarm. Reading a single
ray on all ticks would give both answers even on a nonhalting run.
-/
namespace Rule30.Two.Six.Valve.Grid
open Ray (Table)
open Ray.Field (Board)

variable {m : Nat} (p : Table m) (c : Ray.State m)

theorem bound (n : Nat) : date p c n<9*2^(frontier c n) := by
  induction n with
  | zero =>
    have l := (Finite.record p c 0).2.2.2
    change (Finite.initial c).2.length=c.x+c.y+1 at l
    have g : (Log.input p c).length=frontier c 0+3 := by
      simp only [Log.input,Log.size,Log.header_length,Log.raw,Log.labels,
        List.length_append,List.length_replicate,l,frontier,count,Log.address,
        initialCount,initialWidth,show (Finite.initial c).1=c.pc from rfl]
      omega
    have h := (loaded (Log.input p c)).1
    rw [g,Nat.pow_add,show 2^3=8 from rfl] at h
    rw [date]
    omega
  | succ n ih =>
    have h := (cost p c n).2.2.2
    rw [date]
    omega

def window (n t : Nat) :=
  9*2^(frontier c (n+1)-6)≤t ∧ t<9*2^frontier c (n+1)

theorem inside (n : Nat) : window c n (date p c (n+1)) := by
  refine ⟨?_,bound p c (n+1)⟩
  have h := (cost p c n).2.2.1
  rw [date]
  omega

theorem ordered {i j t u : Nat} (l : i<j) (a : window c i t) (b : window c j u) : t<u := by
  have g : frontier c (i+1)≤frontier c j := by
    clear b
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases e : i=j
      · subst i;exact Nat.le_refl _
      have := jump c j
      have f := ih (by omega)
      omega
  have v := jump c j
  have e := Nat.pow_le_pow_right (by decide : 0<2)
    (show frontier c (i+1)≤frontier c (j+1)-6 by omega)
  unfold window at a b
  omega

theorem unique_window {i j t : Nat} (a : window c i t) (b : window c j t) : i=j := by
  rcases Nat.lt_trichotomy i j with l|h|l
  · exact False.elim ((Nat.lt_irrefl _) (ordered c l a b))
  · exact h
  exact False.elim ((Nat.lt_irrefl _) (ordered c l b a))

theorem repeats (n t k : Nat) :
    sample p c n (t+2^(index c n+1)*k)=sample p c n t := by
  rw [raw,raw,←Log.after_add]
  exact Log.keep ((calibrated _).after _) (Nat.lt_succ_self _) _

theorem opposite (n t : Nat) : sample p c n (t+2^index c n)≠sample p c n t := by
  rw [raw,raw,←Log.after_add]
  have h := (calibrated (Log.input p c)).after t
  rw [Board.read,h.stable]
  have g := (h.rays (index c n)).1
  rw [Nat.one_mul] at g
  exact g

theorem late_report (n k : Nat) :
    sample p c n (date p c (n+1)+2^(index c n+1)*k)=true ↔
      Two.stopped p (iterateSource (Two.step p) c (n+1)) := by
  rw [repeats,report]

end Rule30.Two.Six.Valve.Grid
