import Rule30.HiddenTileIvyUnary

/-! The first failed comparison occurs at the first empty
turn, or at the first table return if exhaustion was earlier.
All earlier comparisons on the entire column agree. -/
namespace Rule30.HiddenTile.Ivy.Fifo
open CTS (Program)

def Ended (p : Program) (w : Word) (n : Nat) := ∀k,line p w k=[] ↔ n≤k
def First (r : Nat → Row) (p t : Nat) := loss r p t ∧ ∀u,u<t → ¬loss r p u

variable {x : Row} {p : Program} {w : Word} {n : Nat}

theorem Ended.positive (e : Ended p w n) (l : w≠[]) : 0<n := by
  exact Nat.pos_of_ne_zero (fun a => l ((e 0).mpr (by omega)))

theorem ended (h : Halts CTS.next CTS.halted (CTS.initial p w)) : ∃n,Ended p w n := by
  have first (k : Nat) (e : line p w k=[]) : ∃n,Ended p w n := by
    induction k with
    | zero =>
      exact ⟨0,fun _ => iff_of_true (line.done e (by omega)) (by omega)⟩
    | succ k ih =>
      by_cases b : line p w k=[]
      · exact ih b
      refine ⟨k+1,fun u => ⟨?_,line.done e⟩⟩
      intro f
      exact Nat.le_of_not_lt (fun z => b (line.done f (by omega)))
  obtain ⟨k,e⟩ := h
  exact first k e

theorem Loaded.switch (g : Loaded x p w) (a : Unary p w) (l : w≠[]) (e : Ended p w n) :
    First (run x) p.size (period*(n-p.size)+24483) := by
  have f := e.positive l
  have u := p.positive
  constructor
  · rw [g.lossAt a _ (by decide),ne_eq,e,e]
    exact ⟨Or.inl rfl,by omega,by omega⟩
  intro t h v
  have c := (g.loss a t).mp v
  rw [ne_eq,e,e] at c
  unfold period offset at *
  omega

theorem Loaded.catches (g : Loaded x p w) (a : Unary p w) (l : w≠[]) :
    (∃t,Fifo.loss (run x) p.size t) ↔ Halts CTS.next CTS.halted (CTS.initial p w) := by
  constructor
  · rintro ⟨t,v⟩
    exact ⟨_,((g.loss a t).mp v).2.2⟩
  intro h
  obtain ⟨_,e⟩ := ended h
  exact ⟨_,(g.switch a l e).1⟩

theorem Loaded.clockStart (g : Loaded x p w) (a : Unary p w) (l : w≠[]) (e : Ended p w n) :
    let T := 194945*max n p.size+24483
    run x T 0≠run x (T-194945*p.size) 0 ∧
      ∀t,194945*p.size≤t → t<T → run x t 0=run x (t-194945*p.size) 0 := by
  dsimp only
  have q := g.switch a l e
  have h := q.1
  unfold Fifo.loss period at h
  constructor
  · rwa [show 194945*max n p.size+24483-194945*p.size=194945*(n-p.size)+24483 by omega,
      show 194945*max n p.size+24483=194945*(n-p.size)+24483+194945*p.size by omega]
  intro t u v
  have z := q.2 (t-194945*p.size) (by unfold period;omega)
  unfold Fifo.loss period at z
  rw [Nat.sub_add_cancel u] at z
  exact Decidable.byContradiction z

end Rule30.HiddenTile.Ivy.Fifo
