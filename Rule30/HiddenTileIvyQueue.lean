import Rule30.HiddenTileIvyTape

/-! Read the complete queue at the same two cells every turn.
The singleton test reads the head. An empty word at site zero
detects exhaustion at exactly its associated turn. -/
namespace Rule30.HiddenTile.Ivy.Fifo
open Willow (Slot older newer)
open Twig (input state Feed Raw)
open CTS (Program)

def packet (r : Nat → Row) (k : Nat) :=
  Willow.pair (r (period*k) 16860) (r (period*k) 16863)
def read (r : Nat → Row) (k : Nat) := tape (packet r k)
def Loaded (x : Row) (p : Program) (w : Word) := Ready x (feed p) (input w)

variable {x : Row} {p : Program} {w : Word} {k : Nat}

theorem actual (g : Ready x f i) (k : Nat) : packet (run x) k=state f 0 i k := by
  have a := Aligned.stored g k
  rw [machine,Fir.view_run,Fir.view,Fir.view] at a
  rw [packet,show run x (period*k) 16860=_ from a.1,
    show run x (period*k) 16863=_ from a.2,Twig.pair.restore]

theorem Loaded.all (g : Loaded x p w) (h : Fits p w) (k : Nat) :
    read (run x) k=line p w k := by
  rw [read,actual g,stateAt h,h k]

theorem Loaded.command (g : Loaded x p w) (h : Fits p w) (k : Nat) :
    Raw (aperture x k) ((line p w k).head?.getD false) := by
  have a := Ready.raw g k
  rwa [stateAt h,(h k).head] at a

theorem Loaded.action (g : Loaded x p w) (h : Fits p w) (k : Nat) :
    read (run x) (k+1)=(read (run x) k).tail ++
      (if run x (194945*k+16075) 1733 then table p k else []) := by
  have a : run x (194945*k+16075) 1733=(line p w k).head?.getD false :=
    (position x k).2.symm.trans (g.command h k).2.2.2.1
  rw [a,g.all h,g.all h,tick]
  cases line p w k with
  | nil => rfl
  | cons b v => cases b <;> simp [takeOne]

theorem Loaded.present (g : Loaded x p w) (h : Fits p w) (k : Nat) :
    occupied x k ↔ (line p w k).head?=some true := by
  rw [Ready.read g,stateAt h,(h k).head]
  cases (line p w k).head? <;> simp

theorem Loaded.exhaustion (g : Loaded x p w) (h : Fits p w) (t : Nat) :
    emptyAt (run x) 0 t ↔ ∃k,t=anchor k+65 ∧ CTS.halted (config p w k) := by
  rw [Ready.empty g]
  apply exists_congr
  intro k
  rw [stateAt h,(h k).empty]
  rfl

theorem Loaded.halts (g : Loaded x p w) (h : Fits p w) :
    (∃t,emptyAt (run x) 0 t) ↔ Halts CTS.next CTS.halted (CTS.initial p w) := by
  constructor
  · rintro ⟨t,a⟩
    obtain ⟨k,_,e⟩ := (g.exhaustion h t).mp a
    exact ⟨k,e⟩
  rintro ⟨k,e⟩
  exact ⟨_,(g.exhaustion h _).mpr ⟨k,rfl,e⟩⟩

theorem installation (p : Program) :
    ∃e : Encoding,(∀w,Loaded (e.row w) p w) ∧
      ∀w,Fits p w →
        (∀k,read (run (e.row w)) k=line p w k) ∧
        ((∃t,emptyAt (run (e.row w)) 0 t) ↔ Halts CTS.next CTS.halted (CTS.initial p w)) := by
  obtain ⟨e,g⟩ := stationary (cyclic p)
  exact ⟨e,g,fun w h => ⟨Loaded.all (g w) h,Loaded.halts (g w) h⟩⟩

end Rule30.HiddenTile.Ivy.Fifo
