import Rule30.HiddenTileDrumPath

/-! The detector is always on. Its first report time follows from
the actual opening and position, with no precomputed deadline. -/
namespace Rule30.HiddenTile.Drum

def First (x : Row) (t : Nat) :=
  alarm.fires (run x t) ∧ ∀ r<t, ¬alarm.fires (run x r)

variable {x : Row} {a : Path} {j n : Nat}

theorem State.first (h : State x j 0) : First x (7*j) := by
  induction j generalizing x with
  | zero => exact ⟨h.hit,fun r l => by omega⟩
  | succ j ih =>
    have v := h.slide
    rw [show (↑(j+1):Int)-1=j by omega] at v
    have q := ih v
    rw [show 7*(j+1)=7+7*j by omega,First,run_add]
    refine ⟨q.1,?_⟩
    intro r hr
    by_cases u : r<7
    · exact (h.hold u).quiet u (by omega)
    have z := q.2 (r-7) (by omega)
    rwa [←run_add,show 7+(r-7)=r by omega] at z

theorem release (h : Until x a (7*n)) (p : ∀ t<7*n, 0<a t)
    (pos : (a (7*n)+n)%13=0) (b : run x (7*n) (a (7*n))=true) :
    First x (7*(n+a (7*n))) := by
  have q := (arm h.cut (by omega) b).first
  rw [show 7*(n+a (7*n))=7*n+7*a (7*n) by omega,First,run_add]
  refine ⟨q.1,?_⟩
  intro r hr
  by_cases u : r<7*n
  · exact h.earlier p r u
  have z := q.2 (r-7*n) (by omega)
  rwa [←run_add,show 7*n+(r-7*n)=r by omega] at z

def Hot (x : Row) (a : Path) (t : Nat) :=
  t%7=0 ∧ (a t+t/7)%13=0 ∧ run x t (a t)=true

def Interface (x : Row) (a : Path) :=
  Before x (field 0) (a 0) ∧ (∀ t, 0<a t) ∧
  ∀ t, Until x a t → ¬pass x a t → Hot x a t

theorem report {t : Nat} (h : Until x a t) (p : ∀ i, 0<a i) (v : Hot x a t) :
    First x (t+7*a t) := by
  obtain ⟨u,m,b⟩ := v
  have q : 7*(t/7)=t := by omega
  have z := release (a:=a) (x:=x) (n:=t/7) (by rwa [q]) (fun i _ => p i)
    (by rwa [q]) (by rwa [q])
  rwa [Nat.mul_add,q] at z

theorem find {t : Nat} (h : Interface x a) (p : ¬pass x a t) :
    ∃ i, Until x a i ∧ Hot x a i := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases good : ∀ i<t, pass x a i
    · exact ⟨t,⟨h.1,good⟩,h.2.2 t ⟨h.1,good⟩ p⟩
    have z : ∃ i<t, ¬pass x a i := by
      apply Classical.byContradiction
      intro q
      exact good fun i l => Classical.byContradiction fun u => q ⟨i,l,u⟩
    obtain ⟨i,l,u⟩ := z
    exact ih i l u

theorem detects (h : Interface x a) :
    alarm.eventually x ↔ ∃ t, Until x a t ∧ Hot x a t := by
  constructor
  · intro hit
    apply Classical.byContradiction
    intro no
    exact never h.1 h.2.1 (fun _ => Classical.byContradiction fun q => no (find h q)) hit
  rintro ⟨t,p,b⟩
  exact ⟨_,(report p h.2.1 b).1⟩

end Rule30.HiddenTile.Drum
