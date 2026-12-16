import Rule30.TagRelayApexBeaconLongRun
import Rule30.TagRelayApexBridgeCompile

/-! Every map on sixteen states has a common protected prefix of 394,913 samples. A single stationary rolling test detects all visits to five, independent of the maps, input and number of updates. -/
namespace Rule30.TagRelay.Apex.Beacon.Long
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)
open Fixed (tone baseline)
set_option Elab.async false

open Sixteen.Switch (Table)

/-- 372 post-signature samples or a dense 146969-tick word. -/
def count := 372
def program (f : Nat → Table) : Stream.Program := fun n => Bridge.compile (f n)
def state (f : Nat → Table) (i : Nibble) : Nat → Nibble
  | 0 => i
  | n+1 => f n (state f i n)

theorem complete (f : Table) : Fits count (Bridge.compile f) := by
  have d : Bridge.gap (Bridge.script f)=43639 := by
    rw [Bridge.gap,Bridge.script,(Sixteen.Switch.geometry _).2]
  intro x y i g
  change Ready x (Bridge.drive (Bridge.script f) y) i at g
  rw [Bridge.drive,Cross.issue,d] at g
  change Frame count x 541678 i
  exact standard g (by decide) (by decide) (by decide) (by decide)

theorem computed (f : Nat → Table) (i : Nibble) (n : Nat) :
    Stream.clock (program f) n=541678*n ∧ Stream.state (program f) i n=state f i n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [Stream.clock,Stream.state,state,ih.1,ih.2,Nat.mul_succ]
    exact ⟨rfl,rfl⟩

theorem tables {x : Row} {f : Nat → Table} {i : Nibble}
    (g : Ready x (Stream.tape (program f) 0) i) (dense : Bool) (t : Nat) :
    test count dense x t ↔ ∃n,t=541678*n+2109 ∧ state f i n=5 := by
  rw [stream (m:=count) g (fun n => complete (f n))]
  apply exists_congr
  intro n
  rw [(computed f i n).1,(computed f i n).2]

theorem execute (f : Nat → Table) (dense : Bool) (i : Nibble) (t : Nat) :
    test count dense (Stream.input (program f) i) t ↔ ∃n,t=541678*n+2109 ∧ state f i n=5 :=
  tables (f:=f) (HiddenTile.Holly.Home.Sixteen.placed _ _) dense t

end Rule30.TagRelay.Apex.Beacon.Long
