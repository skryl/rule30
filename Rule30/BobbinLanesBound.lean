import Rule30.BobbinLanesRay

/-!
A family with a bounded western patch has a common detector
deadline even if no temporal periods were supplied and the
eastern input is arbitrarily long. This argument gives existence.
It does not compute the deadline from the western width.
-/
namespace Rule30.ForwardLoom.Bobbin.Lanes
open HiddenTile.Holly
open HiddenTile.Holly.Home
open HiddenTile.Holly.Home.Four
open HiddenTile.Holly.Home.Four.Station
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 550000

def physical (k : Nat) (x : Row) := rank k x (codeValue [x 4,x 6,x 7])

variable {x : Row} {i : Value} {p : Program} {n : Nat}

theorem raw (k : Nat) (g : Station.Ready x p n i) : physical k x=rank k x i := by
  have h : codeValue [x 4,x 6,x 7]=i := by
    rw [g.cells.1,g.cells.2.1,g.cells.2.2]
    exact (by decide +kernel : ∀u : Value,
      codeValue [u.val.testBit 2,u.val.testBit 1,u.val.testBit 0]=u) _
  rw [physical,h]

theorem persists (g : Station.Ready x p n i) {k r : Nat} (l : k≤r)
    (h : detector.fires (run x (anchor k))) : detector.fires (run x (anchor r)) := by
  obtain ⟨j,a,b⟩ := (atTick g _).mp h
  have d : j≤r := by unfold anchor period at *;omega
  refine (atTick g _).mpr ⟨_,rfl,?_⟩
  rcases b with f|⟨u,v⟩|⟨v,m,z,e⟩
  · exact .inl f
  · exact .inr (.inl ⟨u,by omega⟩)
  exact .inr (.inr ⟨v,m,by omega,e⟩)

variable {α : Type} {rows : α → Row} {ops : α → Program} {pos : α → Nat} {starts : α → Value}

theorem uniform {k : Nat} (g : ∀ a,Station.Ready (rows a) (ops a) (pos a) (starts a))
    (u : ∀ a b,physical k (rows a)=physical k (rows b) → Profile (rows a) (rows b)) :
    ∃ T,∀ a,detector.eventually (rows a) ↔ detector.fires (run (rows a) (anchor T)) := by
  have step (r : Nat) : ∃ T,∀ a,physical k (rows a)<r → detector.eventually (rows a) →
      detector.fires (run (rows a) (anchor T)) := by
    induction r with
    | zero => exact ⟨0,fun _ l => False.elim (by omega)⟩
    | succ r ih =>
      obtain ⟨s,d⟩ := ih
      by_cases h : ∃ a,physical k (rows a)=r ∧ detector.eventually (rows a)
      · obtain ⟨a,f,t,z⟩ := h
        obtain ⟨j,e,_⟩ := (atTick (g a) _).mp z
        subst t
        refine ⟨s+j,?_⟩
        intro b l q
        by_cases y : physical k (rows b)=r
        · exact (u a b (f.trans y.symm) _).mp (persists (g a) (by omega) z)
        exact persists (g b) (by omega) (d _ (by omega) q)
      refine ⟨s,?_⟩
      intro b l q
      have e : physical k (rows b)≠r := fun f => h ⟨_,f,q⟩
      exact d _ (by omega) q
  obtain ⟨T,d⟩ := step (6*2^k)
  exact ⟨T,fun a => ⟨d a (size k _ _),fun h => ⟨_,h⟩⟩⟩

theorem boundedWest (k : Nat) (g : ∀ a,Station.Ready (rows a) (ops a) (pos a) (starts a))
    (w : ∀ a b,∀ j : Int,j< -↑(extent k) → rows a j=rows b j) :
    ∃ T,∀ a,detector.eventually (rows a) ↔ detector.fires (run (rows a) (anchor T)) := by
  apply uniform (k:=k) g
  intro a b h
  rw [raw _ (g a),raw _ (g b)] at h
  exact finitePatch (g a) (g b) h (w _ _)

theorem boundedPeriods (k : Nat) (g : ∀ a,Station.Ready (rows a) (ops a) (pos a) (starts a))
    {a d : Nat} (l : 0<d) (u : a+d≤extent k)
    (v : ∀ j,HiddenTile.Birch.Exterior (rows j) a d) :
    ∃ T,∀ j,detector.eventually (rows j) ↔ detector.fires (run (rows j) (anchor T)) := by
  apply uniform (k:=k) g
  intro r s h
  rw [raw _ (g r),raw _ (g s)] at h
  exact sameBudget (g r) (g s) h l u (v _) (v _)

end Rule30.ForwardLoom.Bobbin.Lanes
