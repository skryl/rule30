import Rule30.HiddenTileIvyCount

/-! The queue size is reconstructed from the fixed instruction
phase and a two-bit physical packet. Its next item is the actual
head sample and the register tests exhaustion on its own. -/
namespace Rule30.HiddenTile.Ivy.Count
open CTS (Program)
open Willow (Slot older)
open Twig (Raw state)
open Fifo (line table config packet)

def read (h : Nat → Nat) (r : Nat → Row) (k : Nat) := tape (h k) (packet r k)
def Loaded (x : Row) (p : Program) (i : Slot) := Ready x (maps p) i

variable {x : Row} {p : Program} {h : Nat → Nat} {k n : Nat} {i : Slot}

theorem Loaded.all (g : Loaded x p i) (s : Profile p h) (a : allowed 1 i) (k : Nat) :
    read h (run x) k=line p (tape 1 i) k := by
  rw [read,Fifo.actual g]
  exact (s.source a k).2

theorem Loaded.command (g : Loaded x p i) (s : Profile p h) (a : allowed 1 i) (k : Nat) :
    Raw (aperture x k) ((line p (tape 1 i) k).head?.getD false) := by
  rw [←(s.source a k).2,tape.head (s.source a k).1]
  exact Ready.raw g k

theorem Loaded.action (g : Loaded x p i) (s : Profile p h) (a : allowed 1 i) (k : Nat) :
    read h (run x) (k+1)=(read h (run x) k).tail ++
      (if run x (194945*k+16075) 1733 then table p k else []) := by
  have u : run x (194945*k+16075) 1733=(line p (tape 1 i) k).head?.getD false :=
    (position x k).2.symm.trans (g.command s a k).2.2.2.1
  rw [u,g.all s a,g.all s a,Fifo.tick]
  cases line p (tape 1 i) k with
  | nil => rfl
  | cons b v => cases b <;> simp [Fifo.takeOne]

theorem Loaded.exhaustion (g : Loaded x p i) (s : Profile p h) (a : allowed 1 i) (t : Nat) :
    emptyAt (run x) 0 t ↔ ∃k,t=anchor k+65 ∧ CTS.halted (config p (tape 1 i) k) := by
  rw [Ready.empty g]
  apply exists_congr
  intro k
  rw [←tape.empty (s.source a k).1,(s.source a k).2]
  rfl

theorem Loaded.halts (g : Loaded x p i) (s : Profile p h) (a : allowed 1 i) :
    (∃t,emptyAt (run x) 0 t) ↔ Halts CTS.next CTS.halted (CTS.initial p (tape 1 i)) := by
  constructor
  · rintro ⟨t,v⟩
    obtain ⟨k,_,e⟩ := (g.exhaustion s a t).mp v
    exact ⟨k,e⟩
  rintro ⟨k,e⟩
  exact ⟨_,(g.exhaustion s a _).mpr ⟨k,rfl,e⟩⟩

theorem installation (p : Program) : ∃e : Encoding,∀w,Loaded (e.row w) p (Twig.input w) :=
  stationary (repeats p)

end Rule30.HiddenTile.Ivy.Count
