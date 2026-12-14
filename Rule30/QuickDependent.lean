import Rule30.QuickReport

/-!
Two outputs on the ordinary row, with a second gate whose live
operand is supplied by the first gate at one physical cell.
-/
namespace Rule30.Quick.Label

open Return (Safe start resume)
open Return.Cutoff (capped)

/-- The first output at p is supplied to the rest of the machine.
The two detectors are silent at every other tick on the ordinary row.
After replacing that single operand, exactly one output remains. -/
def Circuit (u : Row) (limit : Nat) (a : Bool) (f : Bool → Bool) : Prop :=
  ∃ p q, p+4<q ∧ q+4≤limit ∧ Receipt u p a ∧ Receipt u q (f a) ∧
    (∀ t b, (pattern b).fires (run u t) ↔ (t=p ∧ a=b) ∨ (t=q ∧ f a=b)) ∧
    ∀ v : Bool,
      let y := put (run u (p+4)) v
      run y 4 1=v ∧ run y 4 2=v ∧
        ∃ s, 0<s ∧ p+4+s+4≤limit ∧ Sole y s (f v)

private theorem restored {x m : Nat} (r : Safe x) (l : 0<m) :
    run (capped (8*m) x) 4 1=enable (resume x) ∧
    run (capped (8*m) x) 4 2=enable (resume x) := by
  rw [Return.Cutoff.keep r _ _ (by omega) 1 (by decide),
    Return.Cutoff.keep r _ _ (by omega) 2 (by decide),r.entry.1]
  exact ⟨rfl,r.2.1⟩

private theorem splice {x n i z : Nat} {ys : List Entry} {v b : Bool} (r : Safe x)
    (e : log x n=(i,z)::ys) (h : single (log (sent z v) (n-(i+1))) b=true) :
    let y := put (run (capped (8*n) x) (tick i+4)) v
    run y 4 1=v ∧ run y 4 2=v ∧
      ∃ s, 0<s ∧ tick i+4+s+4≤8*n ∧ Sole y s b := by
  obtain ⟨l,rfl,u,_⟩ := head e
  have p := port (r.2.stable i) u
  have htime : Return.Cutoff.time i≤8*n := by unfold Return.Cutoff.time;omega
  have eq := Return.Cutoff.reenter r p v htime
  rw [show 8*n-Return.Cutoff.time i=8*(n-(i+1)) by unfold Return.Cutoff.time;omega] at eq
  obtain ⟨_,s,w⟩ := Return.Cutoff.prepared r p v
  obtain ⟨j,l,a⟩ := only_one s h
  have g := restored (m:=n-(i+1)) s (by omega)
  rw [w] at g
  unfold Return.Cutoff.edit at eq
  dsimp only [tick]
  rw [eq]
  exact ⟨g.1,g.2,tick j,by unfold tick;omega,by unfold tick;omega,a⟩

theorem circuit {x n : Nat} {a : Bool} {f : Bool → Bool} (r : Safe x)
    (h : ∀ v, check x n a v (f v)=true) : Circuit (capped (8*n) x) (8*n) a f := by
  cases e : log x n with
  | nil =>
    have s := h true
    simp [check,e] at s
  | cons u ys =>
    obtain ⟨i,z⟩ := u
    have tests (v : Bool) : z.testBit 3=a ∧ single (log (sent z v) (n-(i+1))) (f v)=true := by
      simpa [check,e] using h v
    have value := (tests a).1
    have data := receipt r (show (i,z)∈log x n by rw [e];simp)
    rw [value] at data
    let y := capped (8*n) x
    have plain : put (run y (tick i+4)) a=run y (tick i+4) := by
      funext j
      by_cases w : j=2
      · subst j;exact data.2.1.symm
      rw [put,if_neg w]
    obtain ⟨j,l,q,s⟩ := (splice r e (tests a).2).2.2
    rw [plain] at s
    refine ⟨tick i,tick i+4+j,by omega,q,data,?_,?_,fun v => splice r e (tests v).2⟩
    · unfold Receipt
      rw [run_add _ (tick i+4) j, Nat.add_assoc (tick i+4) j 4,
        run_add _ (tick i+4) (j+4),Nat.add_assoc (tick i+4) j 8,run_add _ (tick i+4) (j+8)]
      exact s.1
    intro t b
    by_cases k : t<tick i+4
    · rw [leading r e t k,value,or_iff_left (by omega)]
    obtain ⟨m,rfl⟩ : ∃ m, t=tick i+4+m := ⟨t-(tick i+4),by omega⟩
    rw [run_add,s.2,or_iff_right (by omega),Nat.add_left_cancel_iff]

end Rule30.Quick.Label
