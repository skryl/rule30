import Rule30.BobbinReachGeometry

/-! After the wall locks, every replacement above its eleven-cell guard is harmless. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Reach
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Binary (age body)
open Queue.Tower.Sentry.Canal hiding First first
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

variable {x y : Row} {c : Clock} {u w : Word} {b d : Int} {i j k m n p r s t : Nat}

variable (B : Board)

theorem locked {x : Row} (h : Locked x d p) (k : Nat) :
    Locked (run x k) d (p+k) := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih.step.2

theorem closed {x y : Row} (h : Locked x d p) (e : ∀ j≤d+11,y j=x j) : Locked y d p := by
  obtain ⟨u,z,l,a⟩ := h
  exact ⟨fun i => (e _ (by omega)).trans (u i),z,l,fun i g => (a i g).trans (e _ (by omega)).symm⟩

theorem Board.unaffected (l : B.atTick≤t) (z : Nat → Row)
    (u : ∀ j≤B.cut,z 0 j=run B.initial t j)
    (v : ∀ n,∀ j≤B.cut,z (n+1) j=step (z n) j) (a m : Nat) :
    ¬hit (z m) (B.atSite-41*↑a) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  have f := locked B.wall k
  rw [←run_add] at f
  have h : Locked (z m) B.atSite (B.phase+k+m) := by
    induction m with
    | zero => exact closed f u
    | succ m ih => exact closed ih.step.2 (v m)
  exact h.forever a 0

theorem Board.clear (r t : Nat) (h : B.atTick+B.clock.P*2^r+30<t)
    (f : ∀ j<B.point t r,y j=run B.initial t j) :
    ∀ a m : Nat,¬hit (run y m) (B.atSite-41*↑a) := by
  apply B.unaffected (t:=t) (by omega)
  · exact fun j l => f j (Int.lt_of_le_of_lt l (B.outside _ _ h))
  exact fun _ _ _ => rfl

theorem Board.muted (r t : Nat) (h : B.atTick+B.clock.P*2^r+30<t)
    (z : Nat → Row) (f : ∀ j<B.point t r,z 0 j=run B.initial t j)
    (e : ∀ n,∀ j≤B.cut,z (n+1) j=step (z n) j) :
    ∀ a m : Nat,¬hit (z m) (B.atSite-41*↑a) :=
  B.unaffected (t:=t) (by omega) z
    (fun j l => f j (Int.lt_of_le_of_lt l (B.outside _ _ h))) e

end Rule30.ForwardLoom.Bobbin.Fifo.Reach
