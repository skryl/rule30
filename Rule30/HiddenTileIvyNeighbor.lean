import Rule30.HiddenTileIvyCut

/-! No second Ivy station strictly to the west can receive the
eastern data at its writer. The clocks can have any relative
offset. The western controls need not agree between the copies. -/
namespace Rule30.HiddenTile.Ivy
open Twig (Feed Raw)
open Willow (Slot)
open Fir (view)

def Receiving (x : Row) :=
  ∃f i,Ready x f i ∨ Literal.Mounted x f i

def Located (r : Nat → Row) (n : Nat) (j : Int) (x : Row) :=
  ∀u,run x u=view (r (n+u)) j

variable {x y : Row} {r s : Nat → Row} {f : Feed} {n : Nat} {j : Int}

theorem Receiving.observed (g : Receiving x) (k : Nat) :
    Raw (aperture x k) (run x (194945*k+24483) 0) := by
  obtain ⟨f,i,h|h⟩ := g
  · rw [h.column,show sampleAt x k=_ from (h.raw k).2.2.2.1]
    exact h.raw k
  have e := (Literal.Starts.scheduled h).signals k 31 (by decide)
  rw [trace,wave.signal] at e
  rw [show run x (194945*k+24483) 0=_ from e]
  exact h.raw k

theorem Located.atSite (l : Located r n j x) (t : Nat) :
    run x t 0=r (n+t) j := by rw [l,view,Int.add_zero]

theorem located (x : Row) (n : Nat) (j : Int) :
    Located (run x) n j (view (run x n) j) := by
  intro u
  rw [Fir.view_run,run_add]

theorem Insulated.neighbor (g : Insulated r f) (h : Insulated s f)
    (a : Located r n j x) (b : Located s n j y) (u : j<0)
    (v : Receiving x) (w : Receiving y) (k : Nat) :
    (occupied x k ↔ occupied y k) ∧ sampleAt x k=sampleAt y k ∧
    ∀p : Nat,p<232 → aperture x k p=aperture y k p := by
  have e := v.observed k
  have z := w.observed k
  rw [a.atSite,g.same h _ u,←b.atSite] at e
  refine ⟨e.2.2.2.2.trans z.2.2.2.2.symm,
    e.2.2.2.1.trans z.2.2.2.1.symm,fun p l => ?_⟩
  simpa only [Int.zero_add] using (e.1 p l).trans (z.1 p l).symm

theorem Ready.noRelay {i c : Slot} (g : Ready x f i) (h : Ready y f c)
    (u : j<0) (v : Receiving (view (run x n) j)) (w : Receiving (view (run y n) j))
    (k : Nat) :
    (occupied (view (run x n) j) k ↔ occupied (view (run y n) j) k) ∧
    sampleAt (view (run x n) j) k=sampleAt (view (run y n) j) k ∧
    ∀p : Nat,p<232 → aperture (view (run x n) j) k p=aperture (view (run y n) j) k p :=
  g.insulated.neighbor h.insulated (located x n j) (located y n j) u v w k

end Rule30.HiddenTile.Ivy
