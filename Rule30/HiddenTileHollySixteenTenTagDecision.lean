import Rule30.HiddenTileHollySixteenTenTagCounter

/-! No observer needs to execute the counter to decide which
traces contain the alarm word. The alarm appears on the orbit
if and only if some request is illegal. -/
namespace Rule30.HiddenTile.Holly.Home.Sixteen.Ten.Tag.Bank.Stream.Counter
open Count (found)
open Ivy.Fifo (line)

variable {p : Program} {b : Bool} {n m : Nat} {x : Row}

theorem firstIllegal (h : ¬allowed (state p b n) (p n)) :
    ∃k,safe p b k ∧ ¬allowed (state p b k) (p k) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases a : safe p b n
    · exact ⟨n,a,h⟩
    have u : ∃k,k<n ∧ ¬allowed (state p b k) (p k) := by
      apply Classical.byContradiction
      intro z
      apply a
      intro k l
      apply Classical.byContradiction
      intro e
      exact z ⟨k,l,e⟩
    obtain ⟨k,l,e⟩ := u
    exact ih k l e

theorem verdict (g : Present x (supply (stream p) 0) (seed b)) :
    (∃t,found x t) ↔ ∃k,¬allowed (state p b k) (p k) := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro z
    apply silent g _ h
    intro u k _
    exact Classical.byContradiction fun e => z ⟨k,e⟩
  rintro ⟨k,e⟩
  obtain ⟨j,a,l⟩ := firstIllegal e
  rw [appears g]
  exact ⟨_,(stopped a l _).mpr (Nat.le_refl _)⟩

theorem low (g : Present x (supply (stream p) 0) (seed b))
    (a : safe p b n) (l : ¬allowed (state p b n) (p n)) (k : Nat) :
    run x (monitor k) sensor=false ↔ deadline p b n≤k := by
  rw [alarm g,stopped a l]

theorem periodic (h : ∀n,p (n+m)=p n) (n : Nat) :
    stream p (n+m)=stream p n := by rw [stream,stream,h]

theorem isClock (g : Present x (supply (stream p) 0) (seed b))
    (h : ∀n,p (n+m)=p n) (a : ∀k,safe p b k) (t : Nat) :
    run x (period*(3*m)+t) sensor=run x t sensor := by
  have w := running g (3*m)
  have c : supply (stream p) (3*m)=supply (stream p) 0 := by
    simpa using supplyCycle (periodic h) 0
  rw [c] at w
  rw [run_add]
  apply Decidable.byContradiction
  intro z
  obtain ⟨k,_,d⟩ := (trace w g t).mp z
  have e : ∀k,queue (stream p) (seed b) k≠[] := by
    intro j u
    exact forever a j ((Stream.empty _ _ _).mpr u)
  have r := (alarm w k).mpr (d.mpr (e k))
  rw [←run_add,show period*(3*m)+monitor k=monitor (3*m+k) by unfold period monitor;omega] at r
  exact e _ ((alarm g _).mp r)

def script (p : Program) (m : Nat) (u : 0<m) : Script := ⟨m,u,fun i => stream p i.val⟩

theorem closedProgram (h : ∀n,p (n+m)=p n) (u : 0<m) :
    play (script p m u)=stream p := by
  funext k
  change stream p (k%m)=stream p k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases a : k<m
    · rw [Nat.mod_eq_of_lt a]
    have e : stream p ((k-m)%m)=stream p (k-m) := ih _ (by omega)
    rw [show k=k-m+m by omega,Nat.add_mod_right,e,periodic h]

theorem onExteriors (h : ∀n,p (n+m)=p n) (u : 0<m) :
    ∃e : Encoding,∀b : Bool,
      Present (e.row (tape (seed b))) (supply (stream p) 0) (seed b) ∧
      ((∃t,found (e.row (tape (seed b))) t) ↔ ∃k,¬allowed (state p b k) (p k)) ∧
      ((∃k,line (source (script p m u)) (tape (seed b)) k=[]) ↔ ∃k,¬allowed (state p b k) (p k)) := by
  obtain ⟨e,g⟩ := Stream.onExteriors (script p m u)
  rw [closedProgram h u] at g
  refine ⟨e,fun b => ?_⟩
  obtain ⟨a,l⟩ := g (seed b)
  exact ⟨a,verdict a,l.symm.trans (verdict a)⟩

end Rule30.HiddenTile.Holly.Home.Sixteen.Ten.Tag.Bank.Stream.Counter
