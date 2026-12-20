import Rule30.LampStopQuintChoice

/-!
Two different permutations select a visible digit at a position
depending only on the pair, even within an arbitrary longer program.
-/
namespace Rule30.LampStop.Quint
set_option Elab.async false

private theorem different (p q : List Act) (m : p.length=9) (n : q.length=9) (e : p≠q) :
    ∃k : Nat,k<9 ∧ ∃a : Act,∀ (u v : List Act) (j : Int) (s : State) (x : Row) (d : Bool),
      Fits x j (board j (u ++ (if d then p else q) ++ v) s) →
      run x (30*(u.length+k)) (j-12*↑(u.length+k)-port a)=d := by
  have z : ∃k,∃l : k<p.length,∃r : k<q.length,p[k]≠q[k] := by
    apply Classical.byContradiction
    intro h
    exact e (List.ext_getElem (m.trans n.symm)
      (fun i l r => Classical.byContradiction (fun w => h ⟨i,l,r,w⟩)))
  obtain ⟨k,l,r,y⟩ := z
  refine ⟨k,by omega,p[k],?_⟩
  intro u v j s x d h
  cases d
  · rw [if_neg (by decide)] at h
    exact (at_index h k r p[k]).trans (decide_eq_false (Ne.symm y))
  rw [if_pos rfl] at h
  exact (at_index h k l p[k]).trans (decide_eq_true rfl)

theorem choice (f g : State → State) (hf : ∀i j,f i=f j → i=j)
    (hg : ∀i j,g i=g j → i=j) (e : f≠g) :
    ∃k : Nat,k<9 ∧ ∃a : Act,∀ (u v : List Act) (j : Int) (s : State) (x : Row) (d : Bool),
      Fits x j (board j (u ++ (if d then code f else code g) ++ v) s) →
      run x (30*(u.length+k)) (j-12*↑(u.length+k)-port a)=d := by
  apply different _ _ (length f) (length g)
  intro h
  apply e
  funext s
  exact (correct f hf s).symm.trans
    ((congrArg (fun u => eval u s) h).trans (correct g hg s))

end Rule30.LampStop.Quint
