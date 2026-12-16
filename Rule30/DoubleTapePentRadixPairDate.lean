import Rule30.DoubleTapePentRadixPairRun

/-! Every positive first alarm turn is possible using uncopied raw
bits and the same operation. Its source condition is the first one
in the first operand stream. A different seed stays quiet on that
very same stream. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Pair.Date
open Hub (third)
open Queue (tape)

abbrev DataBits := Nat → Bool
def direct (u : DataBits) : Stream := fun k => (u k,false)
def rise (u : DataBits) (k : Nat) := u k=true ∧ ∀j,j<k → u j=false
def firstAlarm (x : Row) (t : Nat) :=
  found x t ∧ detector.fires (run x t) ∧
  ∀s,s<t → ¬found x s ∧ ¬detector.fires (run x s)
def quiet (x : Row) := ∀t,¬found x t ∧ ¬detector.fires (run x t)

variable {x : Row} {u : DataBits} {k : Nat}

theorem prior (h : ∀j,j<k → u j=false) : value (direct u) 0 6 k=6 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [value_succ,ih (fun j l => h j (by omega)),Nat.zero_add,direct,h k (by omega)]
    rfl

theorem stops (h : rise u k) : value (direct u) 0 6 (k+1)=4 := by
  rw [value_succ,prior h.2,Nat.zero_add,direct,h.1]
  rfl

theorem initial (g : Ready x (direct u) 0 6) (h : rise u k) :
    firstAlarm x (anchor (k+1)) := by
  have q : ∃r,anchor (k+1)=anchor r ∧ value (direct u) 0 6 r=4 := ⟨_,rfl,stops h⟩
  refine ⟨(g.report _).1.mpr q,(g.report _).2.mpr q,?_⟩
  intro t l
  rw [(g.report _).1,(g.report _).2]
  suffices ¬∃r,t=anchor r ∧ value (direct u) 0 6 r=4 from ⟨this,this⟩
  rintro ⟨r,s,e⟩
  have a : r≤k := by unfold anchor period at *;omega
  rw [prior (k:=r) (u:=u) (fun j b => h.2 j (by omega))] at e
  exact (by decide : (6 : Value)≠4) e

theorem control (g : Ready x (direct u) 0 7) : quiet x := by
  have high (r : Nat) : third (value (direct u) 0 7 r)=true := by
    induction r with
    | zero => rw [value_zero];decide
    | succ r ih =>
      rw [value_succ,advance,store,(digits _ _ _).2.2,right,ih,direct]
      rfl
  intro t
  rw [(g.report _).1,(g.report _).2]
  suffices ¬∃r,t=anchor r ∧ value (direct u) 0 7 r=4 from ⟨this,this⟩
  rintro ⟨r,_,e⟩
  have h := high r
  rw [e] at h
  exact Bool.false_ne_true h

theorem first_iff (g : Ready x (direct u) 0 6) :
    firstAlarm x (anchor (k+1)) ↔ rise u k := by
  refine ⟨?_,initial g⟩
  intro h
  have low (j : Nat) (l : j<k) : u j=false := by
    induction j using Nat.strongRecOn with
    | ind j ih =>
      cases e : u j with
      | false => rfl
      | true =>
        have b : rise u j := ⟨e,fun i q => ih i q (by omega)⟩
        exact False.elim ((h.2.2 _ (by unfold anchor period;omega)).1 (initial g b).1)
  refine ⟨?_,low⟩
  obtain ⟨r,a,s⟩ := (g.report _).1.mp h.1
  have f : r=k+1 := by unfold anchor period at a;omega
  rw [f,value_succ,prior low,Nat.zero_add,direct] at s
  cases e : u k with
  | true => rfl
  | false =>
    rw [e] at s
    exact False.elim ((by decide : (6 : Value)≠4) s)

def finite (w : List Bool) : DataBits := fun j => w[j]?.getD false

theorem raw (w : List Bool) :
    ∃e : Encoding,
      Ready (e.row (tape 6)) (direct (finite w)) 0 6 ∧
      Ready (e.row (tape 7)) (direct (finite w)) 0 7 ∧
      quiet (e.row (tape 7)) ∧
      ∀j,firstAlarm (e.row (tape 6)) (anchor (j+1)) ↔ rise (finite w) j := by
  have h : ∀k,w.length≤k → direct (finite w) (k+1)=direct (finite w) k := by
    intro j l
    simp only [direct,finite,List.getElem?_eq_none l,List.getElem?_eq_none (show w.length≤j+1 by omega)]
  obtain ⟨e,f⟩ := installation (by decide : 0<1) h
  have a : Ready (e.row (tape 6)) (direct (finite w)) 0 6 := f _
  have b : Ready (e.row (tape 7)) (direct (finite w)) 0 7 := f _
  exact ⟨e,a,b,control b,fun _ => first_iff a⟩

theorem arbitrary (m : Nat) :
    ∃e : Encoding,firstAlarm (e.row (tape 6)) (anchor (m+1)) ∧ quiet (e.row (tape 7)) := by
  let u : DataBits := fun j => decide (j=m)
  have h : ∀k,m+1≤k → direct u (k+1)=direct u k := by
    intro j l
    simp [direct,u,show j≠m by omega,show j+1≠m by omega]
  obtain ⟨e,f⟩ := installation (by decide : 0<1) h
  have a : rise u m := ⟨by simp [u],fun j l => by simp [u,show j≠m by omega]⟩
  exact ⟨e,initial (f _) a,control (f _)⟩

end Rule30.HiddenTile.Holly.Home.Radix.Pair.Date
