import Rule30.ForwardLoomCycleCross

/-! The quiet trajectories cover all intervening ticks. At a frame
boundary both the entire upper continuation and any scheduled
western continuation are allowed. -/
namespace Rule30.ForwardLoom.Cycle
open Seam Watched.Control

structure Route (X : Row) (n : Nat) (Y : Row) : Prop where
  clear : Gap X (2*n) Y
  beats : Tandem.Clock X n Y

theorem Route.eq {X Y : Row} {n : Nat} (h : Route X n Y) : run X (2*n)=Y := h.clear.eq

theorem Route.join {X Y Z : Row} {n m : Nat} (h : Route X n Y) (g : Route Y m Z) :
    Route X (n+m) Z := by
  exact ⟨by rw [Nat.mul_add];exact h.clear.trans g.clear,h.beats.join g.beats⟩

theorem Route.refl (X : Row) : Route X 0 X :=
  ⟨Gap.refl _,rfl,fun _ l => False.elim (Nat.not_lt_zero _ l)⟩

theorem extend {u v : Word} {x : Nat} (h : Recall.Clean u x)
    (g : Recall.Clean v (Store.feed u x)) : Recall.Clean (u++v) x := by
  induction u generalizing x with
  | nil => exact g
  | cons c u ih => exact ⟨h.1,ih h.2 g⟩

theorem Walk.join {a b d : Set15} {u v : Word} (h : Walk a u b) (g : Walk b v d) :
    Walk a (u++v) d := by
  intro x m
  have r := h m
  have s := g r.2
  rw [Store.append]
  exact ⟨extend r.1 s.1,s.2⟩

theorem rhythm (w : Word) : Rhythm (Cycle.pairs w) := by
  induction w with
  | nil => exact .ender
  | cons b w ih => exact .pair b ih

theorem next {u v : Word} (h : Rhythm u) (g : Rhythm v) : Rhythm (u++v) := by
  induction h with
  | ender => exact g
  | pair b _ ih => exact .pair b ih

theorem Walk.motion {u : Word} {a b : Set15} {x n : Nat} (h : Walk a u b)
    (e : Rhythm u) (l : u.length=2*n) (g : low a x) (p : Rail) :
    Route (Recall.line u p x) n (build p (Store.feed u x)) := by
  have k := (h g).1
  have r := k.done p
  rw [l] at r
  exact ⟨r,r.eq,fun j s => Recall.beat e k p j (by omega)⟩

theorem combine (u v : Word) (p : Rail) (x : Nat) :
    Recall.line (u++v) p x=Recall.line u (Recall.pre v p) x := by
  unfold Recall.line
  rw [Recall.append]

end Rule30.ForwardLoom.Cycle
