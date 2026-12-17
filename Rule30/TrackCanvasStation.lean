import Rule30.TagRelayApexStampTable
import Rule30.TagRelayApexLag
import Rule30.HiddenTileHollyApexSocketPeriod

/-!
Attach the four independent input cells to the general sixteen-state
register. The two alarm tests already start at tick zero. The loading
interval is shorter than the gap excluded by the column test.
-/
namespace Rule30.TrackCanvas.Station
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)
open TagRelay.Apex
open TagRelay.Sixteen.Switch (Table)
open TagRelay.Apex.Beacon
set_option Elab.async false

def stock (f : Nat → Table) := Stream.tape (Long.program f) 0
def board (f : Nat → Table) (v : Nibble) := Bank.Socket.base (stock f) v
def visit (k : Nat) := 4714+541678*k
def atVisit (x : Row) (k : Nat) := run x (visit k)
def started (f : Nat → Table) (i : Nibble) (x : Row) :=
  Ready (run x 4714) (stock f) i

variable {x : Row} {f : Nat → Table} {i : Nibble}

theorem enters (f : Nat → Table) (v : Nibble) :
    started f (Bank.phase v) (board f v) := Bank.Socket.enters (stock f) (fun _ => false) v

theorem supply (h : started f i x) (n : Nat) :
    Ready (atVisit x n) ((Bridge.compile (f n)).tape (Stream.tape (Long.program f) (n+1)))
      (Long.state f i n) := by
  have g := Stream.resume (p:=Long.program f) h n
  rw [(Long.computed f i n).1,(Long.computed f i n).2,←run_add] at g
  exact ⟨g.base.trans (Stream.installed (Long.program f) n),g.word⟩

theorem cells (h : started f i x) (n : Nat) :
    Bank.Cells (run x (visit n+663)) (Bank.value (Long.state f i n)) := by
  have z := supply h n
  rw [←(Bank.inverse (Long.state f i n)).2] at z
  rw [run_add]
  exact Bank.raw (Bridge.script (f n)) z

theorem column (h : started f i x) (dense : Bool) (t : Nat) :
    Long.test Long.count dense x t ↔ ∃n,t=visit n+2109 ∧ Long.state f i n=5 := by
  by_cases l : t<4714
  · have z := (Long.frame (p:=Long.program f) h (fun r => Long.complete (f r)) 0).blank
    rw [Stream.clock,run] at z
    exact iff_of_false (fun u => Long.gap u l (by unfold Long.count;omega) z)
      (by rintro ⟨m,e,_⟩;unfold visit at e;omega)
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show 4714≤t by omega)
  rw [Long.shift,Long.tables (f:=f) h]
  exact exists_congr fun n => and_congr (by unfold visit;omega) Iff.rfl

theorem spatial (h : started f i x) (t : Nat) :
    Stamp.detector.fires (run x t) ↔ ∃n,t=visit n ∧ Long.state f i n=5 := by
  constructor
  · intro d
    obtain ⟨n,e,a⟩ := (column h true _).mp (Stamp.dense d)
    exact ⟨n,by omega,a⟩
  rintro ⟨n,rfl,l⟩
  have q := supply h n
  rw [l] at q
  exact Stamp.ready (f n) q

theorem periodic {m : Nat} (h : Echo.Repeats (Long.program f) m) (hm : 0<m) :
    ∃e : Encoding,∀v : Nibble,e.row (Bank.Socket.bits v)=board f v := by
  apply Bank.Socket.fromReturn (stock f) (Stream.clock (Long.program f) m)
  · rw [(Long.computed f 0 m).1];omega
  have g : Ready (run (board f 0) 4714) (Stream.tape (Long.program f) 0) (Bank.phase 0) :=
    enters _ _
  have z := h.ready g
  intro j l
  rw [HiddenTile.Fir.view_run,HiddenTile.Fir.view_run,HiddenTile.Fir.view,HiddenTile.Fir.view,run_add]
  exact (z.base _ (by omega)).trans (g.base _ (by omega)).symm

end Rule30.TrackCanvas.Station
