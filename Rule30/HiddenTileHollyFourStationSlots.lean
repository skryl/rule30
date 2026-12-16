import Rule30.HiddenTileHollyFourStationClock

/-! All four slot observations are stationary. The returning three-bit
packet carries one of eight allowed queues, never all sixteen. -/
namespace Rule30.HiddenTile.Holly.Home.Four.Station
open Fir (view)
open Recurrent (frame)

def head (x : Row) (k : Nat) := run x (period*k+64043) 2560
def secondSlot (x : Row) (k : Nat) := !run x (period*k+64049) 2547
def thirdSlot (x : Row) (k : Nat) := run x (period*k+64023) 2556
def lastSlot (x : Row) (k : Nat) := !run x (period*k+64012) 2566
def pin (x : Row) (k : Nat) := run x (period*k+64012) 2571
def admit (x : Row) (op : Op) (k : Nat) :=
  if op then !run x (period*k+65312) 1966 else !run x (period*k+65416) 1918
def queue (p : Program) (n : Nat) (i : Value) (k : Nat) := items (state (maps p) n i k)

variable {x y : Row} {i : Value} {op : Op} {n : Nat} {p : Program}

theorem codes (i j : Value) : (items i=items j ↔ i=j) ∧ (items i=0 ↔ i=4) := by
  decide +revert +kernel

theorem equation (p : Program) (n : Nat) (i : Value) (k : Nat) :
    queue p n i (k+1)=Ring.turn (p (n+k)) (queue p n i k) := by
  rw [queue,state,queue]
  exact (routed _ _).1.symm

theorem Round.slots (h : Round x i op y) :
    run x 64043 2560=Ring.a (items i) ∧
    (!run x 64049 2547)=Ring.b (items i) ∧
    run x 64023 2556=Ring.c (items i) ∧
    (!run x 64012 2566)=Ring.d (items i) := by
  have a := Ring.exposed h.ring
  simp only [Ring.atHead,Ring.atB,Ring.atC,Ring.atD,mount,Fir.view_run,←run_add,view] at a
  exact a

theorem Round.newest (h : Round x i op y) :
    (if op then !run x 65312 1966 else !run x 65416 1918)=Ring.write op (items i) := by
  have a := Ring.emitted h.ring
  unfold Ring.atD frame mount at a
  rw [Fir.view_run,←run_add,view] at a
  cases op <;> exact a

theorem Ready.slots (g : Ready x p n i) (k : Nat) :
    head x k=Ring.a (queue p n i k) ∧ secondSlot x k=Ring.b (queue p n i k) ∧
    thirdSlot x k=Ring.c (queue p n i k) ∧ lastSlot x k=Ring.d (queue p n i k) := by
  rw [head,secondSlot,thirdSlot,lastSlot,run_add,run_add x (period*k) 64049,
    run_add x (period*k) 64023,run_add x (period*k) 64012]
  exact (g.after k).round.slots

theorem Ready.contact (g : Ready x p n i) (k : Nat)
    (h : queue p n i k=4 ∨ queue p n i k=12) :
    pin x k=head x k := by
  rw [pin,(g.slots k).1,run_add]
  have a := Ring.early (g.after k).round.ring h
  rw [mount,view,orbit] at a
  exact a

theorem Ready.written (g : Ready x p n i) (k : Nat) :
    admit x (p (n+k)) k=Ring.write (p (n+k)) (queue p n i k) := by
  rw [admit,run_add,run_add x (period*k) 65416]
  exact (g.after k).round.newest

theorem Ready.shift (g : Ready x p n i) (k : Nat) :
    head x (k+1)=secondSlot x k ∧ secondSlot x (k+1)=thirdSlot x k ∧
      thirdSlot x (k+1)=lastSlot x k ∧ lastSlot x (k+1)=admit x (p (n+k)) k := by
  obtain ⟨a,b,c,d⟩ := g.slots k
  obtain ⟨e,f,h,j⟩ := g.slots (k+1)
  rw [e,b,f,c,h,d,j,g.written,equation]
  exact Ring.slots _ _

theorem Ready.headGate (g : Ready x p n i) (k : Nat)
    (h : queue p n i k=4 ∨ queue p n i k=12) :
    admit x (p (n+k)) k=if p (n+k) then pin x k else !pin x k := by
  rw [g.written,g.contact k h,(g.slots k).1]
  rcases h with h|h <;> rw [h] <;> cases p (n+k) <;> decide

theorem Ready.readback (g : Ready x p n i) (k : Nat) :
    head x (k+4)=admit x (p (n+k)) k := by
  rw [(g.shift (k+3)).1,(g.shift (k+2)).2.1,(g.shift (k+1)).2.2.1,(g.shift k).2.2.2]

theorem Ready.report (g : Ready x p n i) (t : Nat) :
    (found x t ↔ ∃k,t=anchor k ∧ queue p n i k=0) ∧
    (detector.fires (run x t) ↔ ∃k,t=anchor k ∧ queue p n i k=0) := by
  simp only [g.vertical,g.spatial,queue,fun i => (codes i i).2,true_and]

end Rule30.HiddenTile.Holly.Home.Four.Station
