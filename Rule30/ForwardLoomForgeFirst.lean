import Rule30.ForwardLoomForgeChild

/-! A family with no reserved token written in the first pass.
Arbitrarily many ordinary writes precede the first marked command.
Its stored parent can occupy any odd position. -/
namespace Rule30.ForwardLoom.Forge

def Unmarked (w : Word) := ∀j : Nat,w[j]?=some true → j%2=1

variable {w : Word} {i : Nat}

theorem Unmarked.never (q : Unmarked w) (e : w.length%2=0) :
    ¬Halts CTS.next marked (start w) ∧ ¬alarm.eventually (code.row w) := by
  rw [←intrinsic,criterion]
  have l : ¬∃i,Target w i := by
    rintro ⟨i,u,v⟩
    specialize q i u
    omega
  exact ⟨l,l⟩

theorem Unmarked.before (q : Unmarked w) (k : Nat) (e : k<w.length) :
    ¬marked (epoch w k) := by
  have g := List.getElem?_eq_getElem e
  rw [marked,present _ _ _ g]
  cases a : w[k] with
  | false => simp [issue]
  | true =>
    rw [a] at g
    simp [issue,slot,q k g]

variable (h : Late w i) (u : Earliest w i)
include h u

theorem Late.blank : jobs 0 (w.take i)=[] := by
  have f : ∀m≤i,jobs 0 (w.take m)=[] := by
    intro m q
    induction m with
    | zero => simp [jobs]
    | succ m ih =>
      obtain ⟨l,_⟩ := List.getElem?_eq_some_iff.mp h.1
      have z : m<w.length := by omega
      have b : w[m]=false := by
        cases p : w[m]
        · rfl
        exact False.elim (u m (by omega)
          ⟨(List.getElem?_eq_getElem z).trans (by rw [p]),.inr h.2.2⟩)
      rw [List.take_succ_eq_append_getElem z,jobs_append,ih (by omega),jobs,b,jobs]
      rfl
  exact f i (by omega)

theorem Late.firstSource (q : Unmarked w) :
    marked (epoch w (w.length+1)) ∧
    ∀j,j<w.length+1 → ¬marked (epoch w j) := by
  have r := h.source
  rw [show child w i=w.length+1 by simp [child,h.blank u]] at r
  refine ⟨r.2.2.2,?_⟩
  intro j l
  by_cases e : j<w.length
  · exact q.before j e
  rw [show j=w.length by omega,marked,←Nat.add_sub_cancel w.length 1,r.2.2.1]
  decide

end Rule30.ForwardLoom.Forge
