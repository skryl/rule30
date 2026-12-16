import Rule30.TagRelayApexBraid

/-! Eight adjacent message cells and the cyclic cursor recover the
entire current FIFO, at every ordinary command. One of those cells
is the literal head. No timing or lookup depends on the input. -/
namespace Rule30.TagRelay.Apex.Braid
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)
open HiddenTile.Ivy.Fifo (Word)
open ForwardLoom.Bobbin (source)
open Rule30.Packet (Has)

set_option maxRecDepth 8000
set_option maxHeartbeats 14000000

def byte (u : Nat) := (List.range 8).map u.testBit
def raw (z : Row) (k : Fin 5) := (List.range 8).map (fun j => z (origin k+↑j))
def decode (k : Fin 5) (v : List Bool) : Word :=
  let s := ((List.finRange 9).find? fun s => byte (message (label k s)) == v).getD 8
  contents k s

theorem known (k : Fin 5) (s : Role) :
    decode k (byte (message (label k s)))=contents k s := by decide +revert +kernel

theorem recover {z : Row} {k : Fin 5} {s : Role}
    (g : Has z (origin k) 38 (message (label k s))) : decode k (raw z k)=contents k s := by
  rw [←known k s]
  apply congrArg
  apply List.map_congr_left
  intro j l
  exact (g j (by have := List.mem_range.mp l;omega)).symm

def read (x : Row) (n : Nat) :=
  decode (slot n) (raw (run x (clock n+date (slot n))) (slot n))

variable {s : Role} {x : Row}

theorem readout (g : Prepared x s) (n : Nat) : read x n=queue s n :=
  (recover (s:=role s n) (arrived g n)).trans (identity s n)

theorem bound (g : Prepared x s) (n : Nat) : (read x n).length≤13 := by
  rw [readout g,←identity]
  exact bounded _ _

theorem frame (g : Prepared x s) (n : Nat) :
    let v := read x n
    let high := run x (clock n+date (slot n)) (origin (slot n)+2)
    high=v.head?.getD false ∧
    read x (n+1)=v.drop 1 ++ if high then HiddenTile.Ivy.Fifo.table source n else [] := by
  dsimp only
  rw [readout g,readout g,head g,queue,queue,HiddenTile.Ivy.Fifo.tick]
  cases HiddenTile.Ivy.Fifo.line source (initial s) n with
  | nil => exact ⟨rfl,rfl⟩
  | cons b w => cases b <;> simp [HiddenTile.Ivy.Fifo.takeOne]

theorem periodic {s : Role} (g : Prepared x s) :
    Prepared (run x 88018) (turn s) := by
  have h := execute g 5
  rw [position,show role s 5=turn s from after_five s 0,
    show control 5=control 0 from repeats.tape] at h
  exact h

def board (east : Row) (a b : Bool) := Port.seed (control 0) east a b
def input (a b : Bool) := board (fun _ => false) a b

theorem single (east : Row) (a b c d : Bool) (j : Int) :
    board east a b j≠board east c d j ↔ (j=162 ∧ a≠c) ∨ (j=158 ∧ b≠d) :=
  Port.independent _ _ _ _ _ _ _

theorem armed (east : Row) (a b : Bool) :
    Prepared (run (board east a b) 346) (entry a b) := start (Port.seeded _ _ _ _)

theorem generated {a b : Bool} {i : Nibble}
    (g : Ready x (Port.issue (control 0)) i) (h : Has (run x 12532) 156 7 (Port.size a b)) :
    Prepared (run x 12878) (entry a b) := by
  rw [Prepared,←enter]
  exact Port.generated g h

theorem live (east : Row) (a b : Bool) :
    let y := run (board east a b) 346
    (∀n,read y n=HiddenTile.Ivy.Fifo.line source [false,a,b,false,false] n) ∧
    ∀dense t,Beacon.found false dense y t ↔
      ∃n,t=clock n+2109 ∧ HiddenTile.Ivy.Fifo.line source [false,a,b,false,false] n=[] := by
  dsimp only
  rw [←literal]
  exact ⟨readout (armed _ _ _),alarm (armed _ _ _)⟩

end Rule30.TagRelay.Apex.Braid
