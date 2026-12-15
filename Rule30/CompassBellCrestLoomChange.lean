import Rule30.CompassBellCrestLoomPlace

/-!
Changing one operand digit changes exactly one input to one
record. The complete prefix and suffix of records are identical.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Fold.Loom

inductive Single : Nat → Nat×Nat → Nat×Nat → Prop
  | now {p q} (e : half p=half q) : Single 0 p q
  | later {j p q} (e : digit p=digit q) (g : Single j (half p) (half q)) :
      Single (j+1) p q

def Change (u v : Letters) (i : Nat) (a b : Bool×Bool) :=
  ∃x y,u=x++a::y ∧ v=x++b::y ∧ x.length=i

variable {p q : Nat×Nat} {h j : Nat} {u v : Letters} {a b : Bool×Bool}

theorem Change.prepend (e : Change u v j a b) (z : Letters) :
    Change (z++u) (z++v) (z.length+j) a b := by
  obtain ⟨x,y,rfl,rfl,rfl⟩ := e
  exact ⟨z++x,y,by rw [List.append_assoc],by rw [List.append_assoc],List.length_append⟩

theorem descend (u v : Data) (p : Nat×Nat) :
    down (u++p::v)=down u++half p::down v := by
  simp only [down,List.map_append,List.map_cons]

theorem Single.trace (e : Single j p q) (l : j<h) (m : Nat) (u v : Data) :
    Change (Loom.trace h (u++p::v) m) (Loom.trace h (u++q::v) m)
      (position h (u++p::v).length m u.length j) (probe p j) (probe q j) := by
  induction e generalizing h m u v with
  | @now p q f =>
    cases h with
    | zero => omega
    | succ h =>
      rw [Loom.trace,Loom.trace,batchAppend,batchAppend,descend,descend,f,cell,cell]
      refine ⟨batch (h+1) u++wait (depth (h+1)),wait (depth (h+1)+1)++batch (h+1) v++
        wait m++Loom.trace h (down u++half q::down v) (2*m),?_,?_,?_⟩
      · simp only [List.append_assoc,List.cons_append,probe,digit,high,Nat.testBit_zero]
      · simp only [List.append_assoc,List.cons_append,probe,digit,high,Nat.testBit_zero]
      rw [List.length_append,batchSize,wait,List.length_replicate,position]
  | @later j p q f _ ih =>
    cases h with
    | zero => omega
    | succ h =>
      have z := (ih (h:=h) (by omega) (2*m) (down u) (down v)).prepend
        (batch (h+1) (u++p::v)++wait m)
      rw [List.length_append,batchSize,wait,List.length_replicate] at z
      have r : batch (h+1) (u++q::v)=batch (h+1) (u++p::v) := by
        rw [batchAppend,batchAppend,f]
      rw [Loom.trace,Loom.trace,r,descend,descend,position]
      simp only [probe,half,Nat.testBit_succ,down,List.length_append,List.length_cons,
        List.length_map] at z ⊢
      exact z

theorem Single.script (e : Single j p q) (l : j<h) (u v : Data) :
    Change (Loom.script (seed h (u++p::v))) (Loom.script (seed h (u++q::v)))
      (slot h (u++p::v).length u.length j) (probe p j) (probe q j) := by
  have z := (e.trace l 1 u v).prepend (wait h)
  rw [layout h (by simp),layout h (by simp),plan,plan,slot]
  rw [wait,List.length_replicate] at z
  exact z

def spike (d : Bool) (j : Nat) := if d then (2^j,0) else (0,2^j)

theorem shrinkSpike (d : Bool) (j : Nat) : half (spike d (j+1))=spike d j := by
  unfold half spike;rw [Nat.pow_succ]
  cases d <;> simp

theorem single (d : Bool) (j : Nat) : Single j (0,0) (spike d j) := by
  induction j with
  | zero => exact .now (by cases d <;> rfl)
  | succ j ih =>
    apply Single.later
    · unfold digit high spike;rw [Nat.pow_succ]
      cases d <;> simp
    rw [shrinkSpike]
    exact ih

theorem different (d : Bool) (j : Nat) : probe (spike d j) j=(d,!d) := by
  unfold spike probe;cases d <;> simp [Nat.testBit_two_pow]

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Fold.Loom
