import Rule30.DoubleTapePentRadixOpcodeRun

/-! Three consecutive command writers on the returning packet. The
connector between writers is identical at both internal boundaries.
Only the final connector tests whether the appendant is empty. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Commands
open Hub (first)
open Ivy.Fifo (Word)
open Seven (enable rotate)
open Opcode (source dest back block blockPath beginTape firstPath)

def connector := decode 77 0x32aca99b43a2701f2e02
def clear := decode 84 0x3019af8f355a21026a07e2
def choose (v : Word) := if v.isEmpty then clear else back

set_option maxRecDepth 8000
set_option maxHeartbeats 15000000

theorem connector_cost : cost connector=77 := by decide +kernel
theorem connector_act (i : Value) :
    apply connector (dest i)=source (rotate i) := by decide +revert +kernel
theorem clear_cost : cost clear=84 := by decide +kernel
theorem clear_act (i : Value) :
    apply clear (dest i)=entry (Toggle.routeIn (fun _ => false) (rotate i)) := by
  decide +revert +kernel

theorem cost_choose (v : Word) : cost (choose v)=84 := by
  unfold choose
  split
  · exact clear_cost
  exact Opcode.back_cost

theorem choose_act (v : Word) (i : Value) :
    apply (choose v) (dest i)=entry (Toggle.routeIn (enable v) (rotate i)) := by
  unfold choose
  split
  · rename_i h
    rw [clear_act,show enable v=(fun _ => false) by funext j;simp [enable,h]]
  rename_i h
  rw [Opcode.back_act,show enable v=first by funext j;simp [enable,h]]

def link (y : Row) := load connector (block y)
def last (v : Word) (y : Row) := Seven.stage (choose v) (Seven.outputTape v y)
def middle (v : Word) (y : Row) := link (last v y)
def head (v : Word) (y : Row) := link (middle v y)
def payload (v : Word) (y : Row) := beginTape (head v y)

theorem reindex {a b : Labels} {n : Nat} {f : Tape} (h : Path n a b f) (s : Map) :
    Path n (fun i => a (s i)) (fun i => b (s i)) f :=
  ⟨h.west,fun u => h.step u,fun u v => h.quiet u v⟩

theorem step (s : Map) : Path 102 (fun i => dest (s i)) (fun i => dest (rotate (s i))) link :=
  (Path.code connector connector_cost (fun i => connector_act (s i))).join
    (reindex blockPath (fun i => rotate (s i)))

theorem branchPath (v : Word) :
    Path 102 (fun i => dest (rotate (rotate i))) (accepted (Seven.raised v))
      (Seven.stage (choose v)) := by
  apply Path.advance _ (cost_choose _) id (enable v)
  intro i
  rw [choose_act,(Seven.rotated _).2.2]
  rfl

theorem checked (v : Word) : Path 792 entering (leaving (Seven.update v)) (payload v) :=
  ((((firstPath.join (step id)).join (step rotate)).join (branchPath v)).join
    (Seven.writePath v)).join (Seven.closePath _)

def control (v : Word) : Control := ⟨payload v,Seven.update v,checked v⟩
def Round (x : Row) (i : Value) (v : Word) (y : Row) := Station.Round x i (control v) y

end Rule30.HiddenTile.Holly.Home.Radix.Commands
