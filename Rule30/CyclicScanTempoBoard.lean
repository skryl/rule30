import Rule30.CyclicScanTempoVerdict

/-! The live result of any Hub program shifts the packet date by one
lap. Both dates use exactly the same program length and contact geometry. -/
namespace Rule30.CyclicScan.Tempo
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false

abbrev Board := Hub.Board
def panel (s : Nat) (p : Board) := p.done s+8
def quick (p : Board) (d : Bool) := Hub.fold p.rounds (p.result d)
def edge (n : Nat) (p : Board) := station n+32+4+16*↑p.rounds.length
def opSite (n : Nat) (p : Board) := edge n p+14*↑p.ops.length
def origin (n : Nat) (p : Board) := opSite n p+7*↑p.pins.length
def relay (n : Nat) (p : Board) (v : Bool) :=
  Hub.plate (edge n p) p.rounds (prepare (station n) v)
def logic (n : Nat) (p : Board) (v : Bool) :=
  Bus.prepare (opSite n p) p.ops (relay n p v)
def tape (n : Nat) (p : Board) (v : Bool) :=
  Duet.prepare (origin n p) p.pins (logic n p v)

theorem reserve (n : Nat) (p : Board) (v : Bool) :
    relay n p v (opSite n p-14*↑p.ops.length-1)=false := by
  rw [opSite,Int.add_sub_cancel]
  exact Hub.low _ _

theorem guarded (n : Nat) (p : Board) (v : Bool) :
    logic n p v (origin n p-7*↑p.pins.length-1)=false := by
  rw [origin,Int.add_sub_cancel]
  exact Bus.prepare.reserve _ _ _ (reserve _ _ _)

theorem place (n : Nat) (p : Board) : Hub.seat (edge n p) p.rounds-4=station n+32 := by
  unfold Hub.seat edge;omega

variable {n s : Nat} {p : Board} {v d : Bool} {x : Row}

theorem Entry.ops (h : Entry (run x s) (origin n p) (tape n p v) d) :
    Entry (run x (s+9*p.pins.length)) (opSite n p) (logic n p v) (Duet.fold p.pins d) := by
  have g := Duet.Entry.through h (guarded _ _ _)
  rw [origin,Int.add_sub_cancel] at g
  rw [run_add];exact g

theorem Entry.relays (h : Entry (run x s) (origin n p) (tape n p v) d) :
    Entry (run x (p.startAt s)) (edge n p) (relay n p v) (p.result d) := by
  have g := Bus.Entry.through h.ops (reserve _ _ _)
  rw [opSite,Int.add_sub_cancel] at g
  rw [Hub.Board.startAt,run_add];exact g

theorem Entry.decideAt (h : Entry (run x s) (origin n p) (tape n p v) d) :
    Entry (run x (p.done s)) (station n+32) (prepare (station n) v) (!(quick p d)) := by
  have g := Hub.Entry.finish h.relays (by rw [place,low])
  rw [place] at g
  rw [Hub.Board.done,run_add];exact g

theorem Entry.function (h : Entry (run x s) (origin n p) (tape n p v) d) :
    Face (run x (panel s p)) (station n) v (quick p d) := by
  have g := h.decideAt.both
  rw [Bool.not_not] at g
  rw [panel,run_add];exact g

end Rule30.CyclicScan.Tempo
