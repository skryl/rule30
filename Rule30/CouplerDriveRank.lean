import Rule30.CouplerDriveGraph

/-! A rank permits deletion of edges outside recurrent components.
Witnesses in the reverse direction certify arbitrarily wide strips. -/
namespace Rule30.Coupler.Wicket.Cell.Drive.Graph

set_option maxRecDepth 4096
set_option maxHeartbeats 420000
set_option Elab.async false

structure Filter (g h : Net) where
  rank : g.Vertex → Nat
  image : g.Vertex → h.Vertex
  transport : ∀p b q,g.edge p b q →
    rank q<rank p ∨ (rank q=rank p ∧ h.last (image p)=g.last p ∧
      h.edge (image p) b (image q))

private theorem constant {m : Nat} (f : Nat → Nat) (e : f 0=m)
    (l : ∀j,f (j+1)≤f j) : ∃t,∀i,f (t+i)=f t := by
  induction m using Nat.strongRecOn generalizing f with
  | ind m ih =>
    by_cases d : ∃t,f t<m
    · obtain ⟨j,c⟩ := d
      obtain ⟨t,v⟩ := ih (f j) c (fun i => f (j+i)) rfl (fun i => l _)
      exact ⟨j+t,fun i => by rw [Nat.add_assoc];exact v i⟩
    refine ⟨0,?_⟩
    intro i
    have s : ∀j,f j≤m := by
      intro j
      induction j with
      | zero => exact Nat.le_of_eq e
      | succ j r => exact Nat.le_trans (l j) r
    have w : ¬f (0+i)<m := fun p => d ⟨_,p⟩
    exact (Nat.le_antisymm (s _) (Nat.le_of_not_gt w)).trans e.symm

variable {g h : Net} {n : Nat}

theorem Filter.map (d : Filter g h) (q : Open g n) : Open h n := by
  obtain ⟨s,y,w⟩ := q
  have p (t : Nat) := d.transport _ _ _ (w t).1
  obtain ⟨j,v⟩ := constant (fun i => d.rank (s i)) rfl fun i => by
    rcases p i with a|a
    · exact Nat.le_of_lt a
    exact Nat.le_of_eq a.1
  refine ⟨fun i => d.image (s (j+i)),fun i => y (j+i),?_⟩
  intro i
  rcases p (j+i) with a|a
  · exact False.elim (Nat.ne_of_lt a ((v (i+1)).trans (v i).symm))
  refine ⟨a.2.2,?_⟩
  intro u r
  rw [a.2.1]
  exact (w (j+i)).2 u r

theorem Filter.preserve (d : Filter g h) (x : Infinite g) : Infinite h :=
  fun n => d.map (x n)

theorem impossible (d : Filter (widen g) h) (e : ¬Walk h) :
    ¬Infinite g := fun r => e (empty.mp (d.map ((next.mp r) 0)))

theorem sufficient (family : Nat → Net) (w : ∀k,Walk (family k))
    (d : ∀k,Filter (family (k+1)) (widen (family k))) :
    Infinite (family 0) := by
  have a (n k : Nat) : Open (family k) n := by
    induction n generalizing k with
    | zero => exact empty.mpr (w _)
    | succ n ih => exact lift.mpr ((d k).map (ih (k+1)))
  exact fun n => a n 0

end Rule30.Coupler.Wicket.Cell.Drive.Graph
