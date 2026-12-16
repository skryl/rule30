import Rule30.ForwardLoomPlaitPlan

/-! Fixed spatial and single-column alarms. The scanner can run
for a common bound, or for exactly the left input length. The
right input contributes no term to the latter alarm date. -/
namespace Rule30.ForwardLoom.Plait
open HiddenTile.Holly (Phase)
open HiddenTile.Holly.Home.Nine
open Bobbin.Fifo.Depth (stops)

def Loaded (x : Row) (i j n : Nat) := Ready x (plan i j n) 3
def row (i j n : Nat) := place (supply (control (plan i j n)) 0) 3
def board (u v : Nat) := row (2*u) (2*v) (span (2*u))
def alarm (n : Nat) := period6*endAt n+952
def date (n t : Nat) := ∃k,endAt n≤k ∧ t=period6*k+952

variable {x : Row} {i j n t k : Nat}

theorem installed (i j n : Nat) : Loaded (row i j n) i j n := initial _ _ _

theorem exterior (i j n : Nat) :
    ∃a w,0<w ∧ HiddenTile.Birch.Exterior (row i j n) a w := by
  obtain ⟨a,w,l,_,h⟩ := (repeats i j n).exterior
  refine ⟨a,w,l,fun k => ?_⟩
  rw [row,place,place,if_pos (by omega),if_pos (by omega),h k]

theorem Loaded.alarm (g : Loaded x i j n) (t : Nat) :
    (found x t ↔ intact i j n=true ∧ date n t) ∧
    (detector.fires (run x t) ↔ intact i j n=true ∧ date n t) := by
  rw [Aligned.decode g,Aligned.detect g,and_self]
  constructor
  · rintro ⟨m,rfl,q⟩
    obtain ⟨k,rfl,z,h⟩ := (selected _ _ _ _).mp q
    exact ⟨h,k,z,by unfold anchor period period6;omega⟩
  rintro ⟨h,k,z,rfl⟩
  exact ⟨6*k,by unfold anchor period period6;omega,(selected _ _ _ _).mpr ⟨k,rfl,z,h⟩⟩

theorem Loaded.receipt (g : Loaded x i j n) (k : Nat) (l : endAt n≤k) :
    Retry.packet (run x (period6*k)) ↔ intact i j n=true := by
  have q := Ready.after g k
  rw [latched _ _ l] at q
  have u (r : Nat) (a : r≤7) :
      run x (period6*k) ↑r=(HiddenTile.Holly.data (result (intact i j n))).testBit r := by
    have w : 8≤HiddenTile.Holly.width (result (intact i j n)) := (by decide : ∀p,8≤HiddenTile.Holly.width p) _
    simpa using (q.word r (by omega)).symm
  rw [Retry.packet,show run x (period6*k) 4=_ from u 4 (by decide),
      show run x (period6*k) 5=_ from u 5 (by decide),show run x (period6*k) 6=_ from u 6 (by decide),
      show run x (period6*k) 7=_ from u 7 (by decide)]
  cases intact i j n <;> decide

theorem Loaded.first (g : Loaded x i j n) (h : intact i j n=true) :
    Retry.First x (Plait.alarm n) := by
  have a := (g.alarm (Plait.alarm n)).2.mpr ⟨h,endAt n,Nat.le_refl _,rfl⟩
  refine ⟨confirmed a,a,fun t l => ?_⟩
  rw [(g.alarm t).1,(g.alarm t).2,and_self]
  rintro ⟨_,k,q,e⟩
  unfold Plait.alarm period6 at l
  unfold period6 at e
  omega

theorem Loaded.never (g : Loaded x i j n) (h : intact i j n=false) (t : Nat) :
    ¬found x t ∧ ¬detector.fires (run x t) := by
  rw [(g.alarm t).1,(g.alarm t).2,h]
  simp

theorem Loaded.stops (g : Loaded x (2*i) (2*j) n)
    (l : min (span (2*i)) (span (2*j))≤n) (t : Nat) :
    (found x t ↔ Bobbin.Fifo.Depth.stops (tape (2*i) (2*j)) ∧ date n t) ∧
    (detector.fires (run x t) ↔ Bobbin.Fifo.Depth.stops (tape (2*i) (2*j)) ∧ date n t) := by
  simpa only [decision l] using g.alarm t

theorem depth (i j t : Nat) :
    (found (board i j) t ↔ i=j ∧ date (span (2*i)) t) ∧
    (detector.fires (run (board i j) t) ↔ i=j ∧ date (span (2*i)) t) := by
  have h : intact (2*i) (2*j) (span (2*i))=true ↔ i=j := by
    rw [compare (Nat.min_le_left _ _)]
    omega
  simpa only [h,board] using (installed (2*i) (2*j) (span (2*i))).alarm t

theorem exact (i j : Nat) :
    (∃t,detector.fires (run (board i j) t)) ↔ Bobbin.Fifo.Depth.stops (tape (2*i) (2*j)) := by
  rw [tape,Bobbin.Fifo.Depth.eqRaw]
  constructor
  · rintro ⟨t,h⟩
    exact ((depth i j t).2.mp h).1
  intro h
  exact ⟨alarm (span (2*i)),(depth i j _).2.mpr ⟨h,_,Nat.le_refl _,rfl⟩⟩

end Rule30.ForwardLoom.Plait
