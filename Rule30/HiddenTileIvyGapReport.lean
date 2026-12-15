import Rule30.HiddenTileIvyRise

/-! All-time correspondence between the fixed site-zero
detector and the phase-one launches of the two-rule source. -/
namespace Rule30.HiddenTile.Ivy.Gap
open Literal (Mounted slots)
open Fifo (line config)
open Twig (state Strike Raw)
open Willow (older)

def Loaded (x : Row) (n : Nat) (c b : Bool) := Mounted x (control n c) (header b)
def read (x : Row) (n k : Nat) := tape n k (slots (run x) k)

variable {x : Row} {n k : Nat} {c b : Bool}

theorem Loaded.all (g : Loaded x n c b) (k : Nat) :
    read x n k=line (program n c) [b] k := by
  rw [read,Mounted.packet g]
  exact (source n c b k).2

theorem Loaded.command (g : Loaded x n c b) (k : Nat) :
    Raw (aperture x k) ((line (program n c) [b] k).head?.getD false) := by
  rw [←(source n c b k).2,(source n c b k).1.head]
  exact Mounted.raw g _

theorem Loaded.action (g : Loaded x n c b) (k : Nat) :
    read x n (k+1)=(read x n k).tail ++
      (if run x (194945*k+16075) 1733 then Fifo.table (program n c) k else []) := by
  have h := (position x k).2.symm.trans (g.command k).2.2.2.1
  rw [h,g.all,g.all,Fifo.tick]
  cases line (program n c) [b] k with
  | nil => rfl
  | cons a v => cases a <;> simp [Fifo.takeOne]

theorem Loaded.reports (g : Loaded x n c b) (t : Nat) :
    riseAt (run x) 0 t ↔ ∃q,t=anchor q+18 ∧ marked n c b (q+1) := by
  simp only [Mounted.rise g,rising,slot]

theorem Loaded.exhaustion (g : Loaded x n c b) (t : Nat) :
    emptyAt (run x) 0 t ↔ ∃k,t=anchor k+65 ∧ CTS.halted (config (program n c) [b] k) := by
  rw [Mounted.empty g]
  apply exists_congr
  intro k
  rw [←(source n c b k).1.empty,(source n c b k).2]
  rfl

theorem Loaded.target (g : Loaded x n c b) :
    (∃t,riseAt (run x) 0 t) ↔ Halts CTS.next (Gap.target n c).marked
      (CTS.initial (program n c) [b]) := by
  constructor
  · rintro ⟨t,e⟩
    obtain ⟨q,_,h⟩ := (g.reports t).mp e
    exact ⟨q+1,h⟩
  rintro ⟨k,e⟩
  cases k with
  | zero =>
    change marked n c b 0 at e
    rw [marked.active] at e
    exact False.elim ((by decide : 0%2≠1) e.1)
  | succ k => exact ⟨_,(g.reports _).mpr ⟨k,rfl,e⟩⟩

theorem installation (n : Nat) (c : Bool) :
    ∃e : Encoding,(∀b,Loaded (e.row [b]) n c b) ∧
      ∀j,e.row [true] j≠e.row [false] j ↔ j=16856 := by
  obtain ⟨e,p,g⟩ := Literal.installation (repeats n c)
  let y : Encoding := {e with
    start := fun w => e.start [w[0]?.getD false,true]
    data := fun w => e.data [w[0]?.getD false,true]}
  refine ⟨y,fun b => ?_,fun j => ?_⟩
  · exact g [b,true]
  change e.row [true,true] j≠e.row [false,true] j ↔ _
  rw [p]
  simp

end Rule30.HiddenTile.Ivy.Gap
