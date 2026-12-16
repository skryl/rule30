import Rule30.CompassBellApertureSevenSoundPortRivetFreeGate

/-! Contacts are data from the orbit itself. A quiet result renews
the entry condition with all eastern cells beyond site one still
unrestricted. The alarm, clock and phase markers need no time input. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Free

def input (x : Row) (j : Nat) := run x (26*j+20)
def launch (x : Row) (j : Nat) := ask (input x j)
def Open (x : Row) (j : Nat) := ∀i<j, launch x i=false
def First (x : Row) (j : Nat) := Open x j ∧ launch x j=true

def heard (x : Row) := ∃t, alarm (run x t)=true
def lost (x : Row) := ∃t, gate (run x t)=true ∧ run x t 0=false

structure Loss (x : Row) (t : Nat) : Prop where
  earlier : ∀u<t, Healthy (run x u) u
  due : t%13=12
  on : gate (run x t)=true
  second : strike (run x t)=true
  low : run x t 0=false
  hit : alarm (run x t)=true

variable {x : Row} {j t s : Nat}

theorem Loss.first (h : Loss x t) :
    beat (run x t)=false ∧ (∀u<t, beat (run x u)=decide (u%13=12) ∧
      alarm (run x u)=false) :=
  ⟨by simp [beat,h.low],fun _ l=>(h.earlier _ l).signal⟩

theorem Loss.unique (h : Loss x t) (v : Loss x s) : t=s := by
  have a : ¬s<t := fun e=>Bool.false_ne_true ((h.first.2 _ e).2.symm.trans v.hit)
  have b : ¬t<s := fun e=>Bool.false_ne_true ((v.first.2 _ e).2.symm.trans h.hit)
  omega

theorem renew (h : Entry x) (v : Open x j) : Entry (run x (26*j)) := by
  induction j with
  | zero => exact h
  | succ j ih =>
    have g := v j (by omega)
    rw [launch,input,run_add] at g
    rw [Nat.mul_succ,run_add]
    exact returning (ih (fun _ l=>v _ (by omega))) g

theorem sampleAt (h : Entry x) (v : Open x j) : Face (input x j) ∧
    Report (run x (date j)) (input x j 1) (input x j 3) := by
  rw [input,date,run_add,run_add]
  exact ⟨contact (renew h v),judge (renew h v)⟩

theorem earlier (h : Entry x) (v : Open x j) (l : t<date j) : Healthy (run x t) t := by
  let k := t/26
  let i := t%26
  have u : k≤j := by unfold k date at *;omega
  have e : t=26*k+i := by unfold k i;omega
  have r := renew h (j:=k) (fun q a=>v q (by omega))
  have y : Healthy (run (run x (26*k)) i) i := by
    by_cases m : i<25
    · exact silence r m
    have a := v k (by unfold i date at *;omega)
    rw [launch,input,run_add] at a
    rw [show i=25 by unfold i at *;omega]
    exact (judge r).normal a
  rw [←run_add,←e] at y
  rw [Healthy,Frame,show t%13=i%13 by omega,show t%26=i%26 by omega]
  exact y

theorem failed (h : Entry x) (v : First x j) : Loss x (date j) := by
  have g := (sampleAt h v.1).2
  have m := g.due.slot
  have e : check (input x j 1) (input x j 3)=true := v.2
  exact ⟨fun _ l=>earlier h v.1 l,by unfold date;omega,m.1,m.2.1,
    by rw [g.out,e];rfl,g.hit.trans e⟩

theorem quiet (h : Entry x) (v : ∀j,launch x j=false) (s : Nat) :
    Healthy (run x s) s :=
  earlier h (j:=s) (fun i _=>v i) (by unfold date;omega)

theorem first (v : ∃i,launch x i=true) : ∃j,First x j := by
  obtain ⟨i,g⟩ := v
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases a : Open x i
    · exact ⟨i,a,g⟩
    simp only [Open,Classical.not_forall,not_imp,Bool.not_eq_false] at a
    obtain ⟨j,l,b⟩ := a
    exact ih _ l b

theorem exact (h : Entry x) : heard x ↔ ∃i,launch x i=true := by
  constructor
  · rintro ⟨t,u⟩
    apply Classical.byContradiction
    intro g
    simp only [not_exists,Bool.not_eq_true] at g
    rw [(quiet h g t).signal.2] at u
    contradiction
  intro e
  obtain ⟨i,v⟩ := first e
  exact ⟨_,(failed h v).hit⟩

theorem clock (h : Entry x) : lost x ↔ heard x := by
  rw [exact h]
  constructor
  · rintro ⟨t,u,l⟩
    apply Classical.byContradiction
    intro g
    simp only [not_exists,Bool.not_eq_true] at g
    have a := (quiet h g t).signal.1
    rw [beat,u,l] at a
    have b := (quiet h g t).1.1
    rw [←b,u] at a
    contradiction
  intro e
  obtain ⟨i,v⟩ := first e
  exact ⟨_,(failed h v).on,(failed h v).low⟩

theorem timing (h : Entry x) : Loss x t ↔ ∃j,First x j ∧ t=date j := by
  constructor
  · intro g
    obtain ⟨j,v⟩ := first ((exact h).mp ⟨_,g.hit⟩)
    exact ⟨j,v,g.unique (failed h v)⟩
  rintro ⟨j,v,rfl⟩
  exact failed h v

end Free

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
