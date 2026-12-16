import Rule30.CyclicScanDuetEdit

/-! The same cell receives two independently selectable values on each
of arbitrarily many stages. Either write supports a causal intervention. -/
namespace Rule30.CyclicScan.Duet

set_option Elab.async false

def prepare (j : Int) : List Bool → Row → Row
  | [], y => y
  | p::cs, y => lay j p (prepare (j-7) cs y)

def fold : List Bool → Bool → Bool
  | [], e => e
  | p::cs, e => fold cs (e ^^ p)

theorem prepare.reserve (j : Int) (cs : List Bool) (y : Row)
    (r : y (j-7*↑cs.length-1)=false) : prepare j cs y (j-1)=false := by
  cases cs with
  | nil => simpa [prepare] using r
  | cons p cs => exact low _ _ _

theorem prepare.append (j : Int) (u v : List Bool) (y : Row) :
    prepare j (u++v) y=prepare j u (prepare (j-7*↑u.length) v y) := by
  induction u generalizing j with
  | nil => simp [prepare]
  | cons p u ih =>
    rw [List.cons_append,prepare,prepare,ih,List.length_cons,
      show j-7-7*↑u.length=j-7*↑(u.length+1) by omega]

theorem fold.append (u v : List Bool) (e : Bool) :
    fold (u++v) e=fold v (fold u e) := by
  induction u generalizing e with
  | nil => rfl
  | cons p u ih => rw [List.cons_append,fold,fold,ih]

variable {x y : Row} {j : Int} {e : Bool} {cs : List Bool}

theorem Entry.through (h : Entry x j (prepare j cs y) e) (r : y (j-7*↑cs.length-1)=false) :
    Entry (run x (9*cs.length)) (j-7*↑cs.length) y (fold cs e) := by
  induction cs generalizing x j e with
  | nil => simpa [prepare,fold,run] using h
  | cons p cs ih =>
    rw [List.length_cons,
      show j-7*↑(cs.length+1)-1=j-7-7*↑cs.length-1 by omega] at r
    rw [List.length_cons,show 9*(cs.length+1)=9+9*cs.length by omega,
      show j-7*↑(cs.length+1)=j-7-7*↑cs.length by omega,run_add,fold]
    rw [prepare] at h
    exact ih (h.next (prepare.reserve _ _ _ r)) r

theorem Entry.prefix {u v : List Bool} (h : Entry x j (prepare j (u++v) y) e)
    (r : y (j-7*↑(u++v).length-1)=false) :
    let i := j-7*↑u.length
    Entry (run x (9*u.length)) i (prepare i v y) (fold u e) := by
  rw [prepare.append] at h
  rw [List.length_append] at r
  exact h.through (prepare.reserve _ _ _ (by
    rw [show j-7*↑u.length-7*↑v.length-1=j-7*↑(u.length+v.length)-1 by omega]
    exact r))



theorem Entry.inspect {u v : List Bool} {p : Bool}
    (h : Entry x j (prepare j (u++p::v) y) e)
    (r : y (j-7*↑(u++p::v).length-1)=false) :
    let i := j-7*↑u.length
    let s := 9*u.length
    run x s (i-9)=p ∧ run x s i=fold u e ∧
      (∀ t≤9, run x (s+t) (i-7)=(Duet.column p (fold u e)).testBit t) ∧
      run x (s+2) (i-7)=p ∧ run x (s+9) (i-7)=(fold u e ^^ p) := by
  have a := h.prefix r
  dsimp only [prepare] at a
  have g : ∀ p d : Bool, (Duet.column p d).testBit 2=p ∧
      (Duet.column p d).testBit 9=(d ^^ p) := by decide
  refine ⟨a.pin,a.2.2,?_,?_,?_⟩
  · intro t l
    rw [run_add];exact a.column _ l
  · rw [run_add];exact (a.column _ (by decide)).trans (g p (fold u e)).1
  rw [run_add];exact (a.column _ (by decide)).trans (g p (fold u e)).2

theorem Entry.rewrite {u v : List Bool} {p : Bool}
    (h : Entry x j (prepare j (u++p::v) y) e)
    (r : y (j-7*↑(u++p::v).length-1)=false) (a b : Bool) :
    let i := j-7*↑u.length-7
    let z := repeatAt (run x (9*u.length)) i a b
    Entry (run z (9*v.length)) (i-7*↑v.length) y (fold v ((fold u e ^^ (p ^^ a)) ^^ b)) := by
  have q := h.prefix r
  dsimp only [prepare] at q
  rw [List.length_append,List.length_cons,
    show j-7*↑(u.length+(v.length+1))-1=j-7*↑u.length-7-7*↑v.length-1 by omega] at r
  exact (q.pair (prepare.reserve _ _ _ r) a b).through r

end Rule30.CyclicScan.Duet
