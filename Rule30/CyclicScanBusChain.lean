import Rule30.CyclicScanBusGate

/-! Consecutive fresh pins. Both the write and subsequent read are
physical cells on the same orbit and can be sampled after any prefix. -/
namespace Rule30.CyclicScan.Bus
open ForwardLoom.Braid
set_option Elab.async false

def prepare (j : Int) : List Op → Row → Row
  | [], y => y
  | p::cs, y => lay j p (prepare (j-14) cs y)

def fold : List Op → Bool → Bool
  | [], e => e
  | p::cs, e => fold cs (evaluate p.1 e p.2)

theorem prepare.reserve (j : Int) (cs : List Op) (y : Row)
    (r : y (j-14*↑cs.length-1)=false) : prepare j cs y (j-1)=false := by
  cases cs with
  | nil => simpa [prepare] using r
  | cons p cs => exact low _ _ _

theorem prepare.append (j : Int) (u v : List Op) (y : Row) :
    prepare j (u++v) y=prepare j u (prepare (j-14*↑u.length) v y) := by
  induction u generalizing j with
  | nil => simp [prepare]
  | cons p u ih =>
    rw [List.cons_append,prepare,prepare,ih,List.length_cons,
      show j-14-14*↑u.length=j-14*↑(u.length+1) by omega]

theorem fold.append (u v : List Op) (e : Bool) :
    fold (u++v) e=fold v (fold u e) := by
  induction u generalizing e with
  | nil => rfl
  | cons p u ih => rw [List.cons_append,fold,fold,ih]

variable {x y : Row} {j : Int} {e : Bool} {cs : List Op}

theorem Entry.through (h : Entry x j (prepare j cs y) e) (r : y (j-14*↑cs.length-1)=false) :
    Entry (run x (16*cs.length)) (j-14*↑cs.length) y (fold cs e) := by
  induction cs generalizing x j e with
  | nil => simpa [prepare,fold,run] using h
  | cons p cs ih =>
    rw [List.length_cons,
      show j-14*↑(cs.length+1)-1=j-14-14*↑cs.length-1 by omega] at r
    rw [List.length_cons,show 16*(cs.length+1)=16+16*cs.length by omega,
      show j-14*↑(cs.length+1)=j-14-14*↑cs.length by omega,run_add,fold]
    rw [prepare] at h
    exact ih (h.next (prepare.reserve _ _ _ r)) r

theorem Entry.prefix {u v : List Op} (h : Entry x j (prepare j (u++v) y) e)
    (r : y (j-14*↑(u++v).length-1)=false) :
    let i := j-14*↑u.length
    Entry (run x (16*u.length)) i (prepare i v y) (fold u e) := by
  rw [prepare.append] at h
  rw [List.length_append] at r
  exact h.through (prepare.reserve _ _ _ (by
    rw [show j-14*↑u.length-14*↑v.length-1=j-14*↑(u.length+v.length)-1 by omega]
    exact r))


theorem Entry.inspect {u v : List Op} {p : Op}
    (h : Entry x j (prepare j (u++p::v) y) e)
    (r : y (j-14*↑(u++p::v).length-1)=false) :
    let i := j-14*↑u.length
    let z := run x (16*u.length)
    z (i-8)=p.2 ∧ z i=fold u e ∧
      run x (16*u.length+12) (i-10)=evaluate p.1 (fold u e) p.2 ∧
      run x (16*u.length+16) (i-14)=evaluate p.1 (fold u e) p.2 := by
  have a := h.prefix r
  dsimp only [prepare] at a
  refine ⟨a.pin,a.2.2,by rw [run_add];exact a.fresh,?_⟩
  rw [run_add]
  apply (a.next _).2.2
  apply prepare.reserve
  rw [List.length_append,List.length_cons] at r
  exact Eq.trans (congrArg y (by omega)) r

end Rule30.CyclicScan.Bus
