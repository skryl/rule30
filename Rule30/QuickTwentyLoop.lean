import Rule30.QuickTwentyFlip

/-!
A recurring main instruction and a conditional second instruction.
The second fires eight ticks after the first precisely on a high
result. Both paths meet the next main instruction twenty ticks after
the first. Each main instruction supplies its own editable latch.
-/
namespace Rule30.Quick.Twenty
open Pace (Active)

def Runs (u : Row) := ∃ x, Active x ∧ u=row x
def Gate (u : Row) :=
  let r := Pace.answer (run u 1)
  run u 7 2=r ∧ run u 8 1=(!r) ∧ run u 8 2=r

structure Choice (z : Row) (v : Bool) : Prop where
  left : z 1=v
  right : z 2=v
  exact : ∀ t, t≤13 → (Report (run z t) ↔ (t=1 ∧ v=true) ∨ t=13)
  extra : (token false).fires (run z 1) ↔ v=true
  gate : v=true → Gate z
  continues : Runs (run z 12)

theorem choice {x : Nat} {v : Bool} (a : Copies x v) : Choice (second x) v := by
  refine ⟨a.1,a.2,announcement a,?_,?_,_,renewed x,reset_all x⟩
  · have z := (announcement a 1 (by decide))
    have f : ¬(token true).fires (run (second x) 1) := by
      rw [shown _ _ (by decide),match_token]
      rintro ⟨w,_⟩
      exact (show ground (8+1) 6≠ground (tag true) 6 by decide) (w 6)
    simpa [Report,f] using z
  intro h
  subst v
  exact secondary a

def answer (u : Row) := nand (run u 1 3) (run u 1 4)

structure Decision (u : Row) (i : Index) : Prop where
  main : (token true).fires (run u 1)
  only : ∀ t, t<20 → ∀ j, (latch j).fires (run u t) ↔ t=stage i ∧ j=i
  data : value i=answer u
  actual : run u (stage i) 2=answer u
  before : ∀ t, t<8 → (Report (run u t) ↔ t=1)
  path : Choice (run u 8) (answer u)
  edit : ∀ v, Choice (run (put (run u (stage i)) v) (8-stage i)) v

variable {x : Nat} {u : Row}

theorem read (h : Active x) : answer (row x)=Pace.result x := by
  rw [answer,show_at h.1 _ (by decide)]
  rfl

theorem decision (h : Active x) : Decision (row x) (choose x) := by
  have a := valid h
  refine ⟨(main h 1).mpr rfl,?_,a.1.trans (read h).symm,?_,?_,?_,?_⟩
  · intro t ht j
    have p := unique h 0 t j ht
    simp only [Nat.mul_zero,Nat.zero_add,round] at p
    rw [p]
    change t=stage j ∧ j=choose x ↔ _
    constructor <;> rintro ⟨k,rfl⟩ <;> exact ⟨k,rfl⟩
  · have p := seen h 0
    simp only [Nat.mul_zero,Nat.zero_add,round] at p
    exact (payload p).trans (a.1.trans (read h).symm)
  · intro t ht
    rw [exact h];omega
  · rw [show_at h.1 8 (by decide),first,read h]
    exact choice ⟨Pace.update h,h.1.next.1.trans (Pace.update h)⟩
  intro v
  obtain ⟨y,p,e⟩ := intervention h 0 v
  simp only [Nat.mul_zero,Nat.zero_add,round] at e
  rw [e]
  exact choice p

theorem Runs.later (h : Runs u) (k : Nat) : Runs (run u (20*k)) := by
  obtain ⟨x,a,rfl⟩ := h
  exact ⟨_,active a _,full a.1 _⟩

theorem Runs.decision (h : Runs u) (k : Nat) : ∃ i, Decision (run u (20*k)) i := by
  obtain ⟨x,a,e⟩ := h.later k
  rw [e]
  exact ⟨_,Twenty.decision a⟩

theorem Runs.primary (h : Runs u) (t : Nat) :
    (token true).fires (run u t) ↔ t%20=1 := by
  obtain ⟨x,a,rfl⟩ := h
  exact main a t

theorem Runs.additional (h : Runs u) (t : Nat) :
    (token false).fires (run u t) ↔ t%20=9 ∧ answer (run u (20*(t/20)))=true := by
  obtain ⟨x,a,rfl⟩ := h
  rw [extra a,full a.1,read (active a _)]

theorem Runs.frequent (h : Runs u) (k : Nat) :
    ∃ j, k≤j ∧ j<k+2 ∧ (token false).fires (run u (20*j+9)) := by
  obtain ⟨x,a,rfl⟩ := h
  exact recurring a k

theorem Runs.gates (h : Runs u) (k : Nat) :
    ∃ j, k≤j ∧ j<k+2 ∧ (token false).fires (run u (20*j+9)) ∧ Gate (run u (20*j+8)) := by
  obtain ⟨j,l,r,t⟩ := h.frequent k
  have p := (h.additional _).mp t
  rw [show (20*j+9)/20=j by omega] at p
  obtain ⟨i,d⟩ := h.decision j
  exact ⟨j,l,r,t,by rw [run_add];exact d.path.gate p.2⟩

theorem Runs.marked (h : Runs u) (k : Nat) :
    ∃ i, (∀ t, t<20 → ∀ j, (latch j).fires (run u (20*k+t)) ↔ t=stage i ∧ j=i) ∧
      run u (20*k+stage i) 2=answer (run u (20*k)) ∧
      (∀ v, Choice (run (put (run u (20*k+stage i)) v) (8-stage i)) v) := by
  obtain ⟨i,d⟩ := h.decision k
  exact ⟨i,fun t l j => by rw [run_add];exact d.only t l j,
    by rw [run_add];exact d.actual,fun v => by rw [run_add _ (20*k)];exact d.edit v⟩

end Rule30.Quick.Twenty
