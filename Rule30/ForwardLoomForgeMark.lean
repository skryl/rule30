import Rule30.ForwardLoomForgeSource

/-! For an odd tape, every appendant begins in phase one of the
next pass. Its second, newly written bit therefore issues 11. -/
namespace Rule30.ForwardLoom.Forge

def Target (w : Word) (i : Nat) :=
  w[i]?=some true ∧ (i%2=0 ∨ w.length%2=1)

def child (w : Word) (i : Nat) :=
  w.length+(jobs 0 (w.take i)).length+1

theorem add (c : State) (m n : Nat) :
    iterateSource CTS.next c (m+n)=
      iterateSource CTS.next (iterateSource CTS.next c m) n := by
  induction m generalizing c with
  | zero => simp [iterateSource]
  | succ m ih => rw [Nat.succ_add,iterateSource,iterateSource,ih]

theorem fragments {w : Word} {i : Nat} (h : w[i]?=some true) :
    jobs 0 w=jobs 0 (w.take i) ++
      [slot i,true] ++ jobs (i+1) (w.drop (i+1)) := by
  obtain ⟨u,g⟩ := List.getElem?_eq_some_iff.mp h
  have z := jobs_append 0 (w.take i) (w.drop i)
  rw [List.take_append_drop,List.length_take,Nat.min_eq_left (by omega),Nat.zero_add,
    List.drop_eq_getElem_cons u, g,jobs,←List.append_assoc] at z
  exact z

theorem born {w : Word} {i : Nat} (h : w[i]?=some true) (e : w.length%2=1) :
    marked (epoch w (child w i)) := by
  unfold child marked
  have ep (j : Nat) : epoch w (w.length+j+1)=
      CTS.next (iterateSource CTS.next (epoch w w.length) j) := by
    unfold epoch
    rw [show w.length+j+1=w.length+(j+1) by omega,add,add]
    rfl
  have f := fragments h
  rw [List.append_assoc] at f
  rw [ep,done,f,pass]
  simp only [List.cons_append,List.nil_append]
  rw [command,List.cons_append,emittedAt]
  have l := length_jobs 0 (w.take i)
  simp [issue,slot,show (w.length+(jobs 0 (w.take i)).length+1)%2=0 by omega]

theorem hits {w : Word} {i : Nat} (h : Target w i) :
    Halts CTS.next marked (start w) := by
  rcases h with ⟨q,e|e⟩
  · refine ⟨i,?_⟩
    change marked (epoch w i)
    rw [marked,present _ _ _ q]
    simp [issue,slot,e]
  exact ⟨_,born q e⟩

end Rule30.ForwardLoom.Forge
