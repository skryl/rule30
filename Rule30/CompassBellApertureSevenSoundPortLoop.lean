import Rule30.CompassBellApertureSevenSoundPortTable

/-! After fourteen quiet samples any upper extension of the wall
is in the domain of the same gate. No assumptions on the eastern
tail are used. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Port
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Canal (Lower)

def Armed (x : Row) := Lower x 0 0 ∧ Quiet x 14
def test (n : Nat) := 17+13*n
def sample (x : Row) (n : Nat) := passes (run x (test n))
def Clear (x : Row) (n : Nat) := ∀j<n,sample x j=true
def At (x : Row) (n : Nat) :=
  Quiet x (test n) ∧ Lower (run x (test n)) 0 4 ∧ Front (run x (test n))

variable {x : Row} {t k j n : Nat}

private theorem more (q : Quiet x t) (h : Canal.trace (run x t) 0 j k) : Quiet x (t+k) := by
  intro i l a
  by_cases s : i<t
  · exact q i s a
  rw [show i=t+(i-t) by omega,run_add] at a
  exact (h.1 _ (show i-t<k by omega)).2 ((Canal.atZero _).mp a)

theorem initial (h : Armed x) : At x 0 := by
  obtain ⟨a,b⟩ := synchronize h.1 h.2
  obtain ⟨r,o⟩ := enter (a.2.phase (by decide)) b
  rw [At,show test 0=13+4 from rfl]
  refine ⟨more (fun i l => h.2 i (by omega)) r,?_⟩
  rw [run_add];exact ⟨r.2,o⟩

theorem next (a : At x n) (e : sample x n=true) : At x (n+1) := by
  obtain ⟨h,b⟩ := renew a.2.1 a.2.2 e
  rw [At,show test (n+1)=test n+13 by unfold test;omega]
  exact ⟨more a.1 h,by rw [run_add];exact ⟨h.2.phase (by decide),b⟩⟩

theorem inspect (l : Lower x 0 0) (a : At x n) (e : sample x n=false) :
    First x (test n+7) ∧ Break x (test n+8) := by
  obtain ⟨h,b⟩ := trip a.2.1 a.2.2 e
  have f : First x (test n+7) :=
    ⟨by rw [run_add];exact (Canal.atZero _).mpr b,more a.1 h⟩
  exact ⟨f,failure l f (by unfold test;omega) (by unfold test;omega)⟩

theorem continued (h : Armed x) (e : Clear x n) : At x n := by
  induction n with
  | zero => exact initial h
  | succ n ih => exact next (ih (fun i l => e i (by omega))) (e n (by omega))

theorem survive (h : Armed x) (p : Quiet x (test n+8)) : Clear x (n+1) := by
  induction n with
  | zero =>
    intro i l
    rw [show i=0 by omega]
    by_cases a : sample x 0=true
    · exact a
    exact False.elim (p _ (by omega) (inspect h.1 (initial h) (Bool.eq_false_iff.mpr a)).1.1)
  | succ n ih =>
    have v := ih (fun i l => p i (by unfold test at *;omega))
    intro i l
    by_cases a : i<n+1
    · exact v _ a
    rw [show i=n+1 by omega]
    by_cases a : sample x (n+1)=true
    · exact a
    exact False.elim (p _ (by omega) (inspect h.1 (continued h v) (Bool.eq_false_iff.mpr a)).1.1)

theorem departure (h : Armed x) (e : Clear x n) (a : sample x n=false) :
    First x (test n+7) ∧ Break x (test n+8) :=
  inspect h.1 (continued h e) a

theorem silent (h : Armed x) (e : ∀n,sample x n=true) : Rings x ∧ ¬Watched.alarm.eventually x := by
  have g : ¬Watched.alarm.eventually x := by
    rintro ⟨i,a⟩
    exact (continued h (n:=i) (fun j _ => e j)).1 i (by unfold test;omega) a
  exact ⟨quiet h.1 g,g⟩

theorem earliest (x : Row) (p : ∃n,sample x n=false) : ∃n,Clear x n ∧ sample x n=false := by
  obtain ⟨n,a⟩ := p
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∃i<n,sample x i=false
    · obtain ⟨i,l,e⟩ := h
      exact ih i l e
    refine ⟨n,?_,a⟩
    intro i l
    cases v : sample x i
    · exact False.elim (h ⟨i,l,v⟩)
    rfl

theorem characterize (h : Armed x) :
    (alarmBit.eventually x ↔ ∃n,sample x n=false) ∧
    (Failed x ↔ ∃n,sample x n=false) ∧
    (Rings x ↔ ∀n,sample x n=true) := by
  by_cases p : ∃n,sample x n=false
  · obtain ⟨n,u,a⟩ := earliest x p
    have f := (departure h u a).2
    exact ⟨iff_of_true ⟨_,f.first.1⟩ p,iff_of_true f.failed p,iff_of_false
      (fun g => g.safe.2 f.failed) (fun g => Bool.false_ne_true (a.symm.trans (g n)))⟩
  have e : ∀n,sample x n=true := by
    intro i
    cases a : sample x i
    · exact False.elim (p ⟨i,a⟩)
    rfl
  have g := (silent h e).1
  exact ⟨iff_of_false g.safe.1 p,iff_of_false g.safe.2 p,iff_of_true g e⟩

end Rule30.Watched.Control.Seven.Edge.Sound.Port
