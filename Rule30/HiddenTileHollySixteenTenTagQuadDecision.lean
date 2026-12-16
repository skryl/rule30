import Rule30.HiddenTileHollySixteenTenTagQuadValue

/-! Incrementing at three or decrementing at zero gives an alarm.
Every other request implements the indicated arithmetic update.
Once empty, the tape stays empty on every later visit. -/
namespace Rule30.HiddenTile.Holly.Home.Sixteen.Ten.Tag.Quad.Stream.Counter
open Count (found anchor)

def legal (v : Value) (o : Op) := 1≤v.val+o.val ∧ v.val+o.val≤4
def change (v : Value) (o : Op) : Value := ⟨(v.val+o.val+3)%4,by omega⟩
def value (f : Feed) (v : Value) : Nat → Value
  | 0 => v
  | n+1 => change (value f v n) (f n)
def valid (f : Feed) (v : Value) (n : Nat) := ∀j,j<n → legal (value f v j) (f j)
def fails (f : Feed) (v : Value) (n : Nat) := valid f v n ∧ ¬legal (value f v n) (f n)
def deadline (f : Feed) (n : Nat) := if f n=0 then 5*(n+1) else 5*(n+2)

variable {f : Feed} {v : Value} {n m : Nat} {x : Row}

theorem arithmetic (v : Value) (o : Op) (h : legal v o) :
    (change v o).val+1=v.val+o.val ∧ follow o (code v)=code (change v o) := by
  unfold legal at h
  decide +revert +kernel

theorem realized (h : valid f v n) : state f (code v) n=code (value f v n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [state,ih (fun j a => h _ (by omega)),value,(arithmetic _ _ (h n (by omega))).2]

theorem rightBits (g : Present x (supply f 0) (record (code v))) (h : valid f v n) :
    run x (period*(5*n)) 5=(value f v n).val.testBit 1 ∧
    run x (period*(5*n)) 7=(value f v n).val.testBit 0 := reads g (realized h)

theorem vacant (f : Feed) (r : Active) (k : Nat) :
    queue f r k=[] ↔ state f r (k/5)=0 := by
  have z : ∀o : Op,∀a : Active,∀t : Fin 5,content o a t.val=[] ↔ a=0 := by decide +kernel
  exact z _ _ ⟨k%5,by omega⟩

theorem staysEmpty {r : Active} (g : state f r n=0) (a : n≤m) : state f r m=0 := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le a
  clear a
  induction u with
  | zero => exact g
  | succ u ih =>
    rw [Nat.add_succ,state,ih]
    exact (by decide : ∀o : Op,follow o 0=0) _

theorem untilFailure (h : fails f v n) (k : Nat) :
    queue f (code v) k=[] ↔ deadline f n≤k := by
  obtain ⟨a,d⟩ := h
  have u := realized a
  have z : state f (code v) (n+1)=if f n=0 then 0 else 1 := by
    rw [state,u]
    unfold legal at d
    exact (by decide +kernel : ∀w : Value,∀o : Op,¬(1≤w.val+o.val ∧ w.val+o.val≤4) →
      follow o (code w)=(if o=0 then 0 else 1)) _ _ d
  rw [vacant,deadline]
  split
  · rename_i p
    rw [if_pos p] at z
    refine ⟨fun b => ?_,fun b => staysEmpty z (by omega)⟩
    apply Decidable.byContradiction
    intro l
    have r := staysEmpty b (show k/5≤n by omega)
    rw [u] at r
    exact (by decide : ∀w : Value,code w≠0) _ r
  rename_i p
  rw [if_neg p] at z
  have y : state f (code v) (n+2)=0 := by
    rw [state,z]
    exact (by decide : ∀o : Op,follow o 1=0) _
  refine ⟨fun b => ?_,fun b => staysEmpty y (by omega)⟩
  apply Decidable.byContradiction
  intro l
  have r := staysEmpty b (show k/5≤n+1 by omega)
  rw [z] at r
  contradiction

theorem healthy (h : ∀n,valid f v n) (k : Nat) : queue f (code v) k≠[] := by
  rw [ne_eq,vacant,realized (h _)]
  exact (by decide : ∀w : Value,code w≠0) _

theorem detector (g : Present x (supply f 0) (record (code v))) (h : fails f v n) (t : Nat) :
    found x t ↔ ∃k,t=anchor k ∧ deadline f n≤k := by
  simp only [alarmStarts g,untilFailure h]

theorem firstIllegal (h : ¬legal (value f v n) (f n)) : ∃k,fails f v k := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases a : valid f v n
    · exact ⟨n,a,h⟩
    have u : ∃k,k<n ∧ ¬legal (value f v k) (f k) := by
      apply Classical.byContradiction
      intro z
      apply a
      intro k l
      apply Classical.byContradiction
      intro e
      exact z ⟨k,l,e⟩
    obtain ⟨k,l,e⟩ := u
    exact ih k l e

theorem verdict (g : Present x (supply f 0) (record (code v))) :
    (∃t,found x t) ↔ ∃k,¬legal (value f v k) (f k) := by
  rw [appears g]
  constructor
  · rintro ⟨k,b⟩
    apply Classical.byContradiction
    intro z
    exact healthy (v:=v) (f:=f)
      (fun _ j _ => Classical.byContradiction fun e => z ⟨j,e⟩) k b
  rintro ⟨k,e⟩
  obtain ⟨j,a⟩ := firstIllegal e
  exact ⟨_,(untilFailure a _).mpr (Nat.le_refl _)⟩

end Rule30.HiddenTile.Holly.Home.Sixteen.Ten.Tag.Quad.Stream.Counter
