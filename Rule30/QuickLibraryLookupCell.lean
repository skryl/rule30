import Rule30.QuickLibraryPace

/-!
A 96-site cell carries one literal bit at offset 85. Either value
transmits the common pulse in 72 ticks. Thirteen ticks after a pulse
reaches the cell, a pair of physical outputs depends on its datum.
-/
namespace Rule30.Quick.Seven.Library.Braid.Lookup
open Packet Plan.Packed Pace

abbrev Table := Nat → Bool

def cells (p : Table) : Nat → List Tile
  | 0 => []
  | n+1 => .cell (p n)::cells p n

theorem cells_width (p : Table) (n : Nat) : span (cells p n)=96*n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [cells,span,Tile.width,ih];omega

theorem cell_literal (b : Bool) (i : Nat) :
    (Tile.cell b).init.testBit i =
      if i=85 then b else Nat.testBit 0x949652d94b6594b652d94b65 i := by
  by_cases h : i=85
  · subst i
    cases b <;> decide +kernel
  rw [Tile.init,Nat.testBit_or]
  rw [if_neg h]
  cases b
  · simp
  rw [if_pos rfl,Nat.testBit_two_pow]
  simp [h,Ne.symm h]

def active (b : Bool) := join 1 96 ((Tile.cell b).view 11) Pace.pulse

def loss := 0xf03e1c000f03e1c000

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1500000 in
private theorem checked (b : Bool) :
    Trace.accepts (fun i => edge (11+i)) Pace.pulse 10 loss 0 106 [active b] 72=true := by
  cases b <;> decide +kernel

theorem cross (b : Bool) : Cross [.cell b] Pace.pulse Pace.pulse 72 := by
  refine ⟨by decide, ?_⟩
  intro x j bed ready
  have first : Has x (j-96) 96 ((Tile.cell b).view 11) := bed.head
  have word : Has x (j-96) 106 (active b) :=
    first.append (by rw [show j-96+↑(96:Nat)=j by omega];exact ready)
  have inList : Trace.window x (j-96) 106 ∈ [active b] := by
    rw [Trace.crop word (Nat.le_refl _),List.mem_singleton]
    cases b <;> decide +kernel
  have reached := Trace.sound inList (checked b)
  rw [show (↑(span [Tile.cell b]):Int)=96 by rfl]
  simpa only [Guard,Nat.zero_add] using reached

variable {x : Row} {j : Int} {b : Bool}

private theorem outputs (b : Bool) : ∀ r : Fin 16,
    let y := Packet.evolve (join 1 106 (active b) r.val) 13
    y.testBit 82=(!b) ∧ y.testBit 83=b := by
  cases b <;> decide +kernel

theorem pulse_read (data : Has x (j-96) 96 ((Tile.cell b).view 11))
    (tag : Has x j 10 Pace.pulse) :
    run x 1 (j-10)=b ∧ run x 13 (j-1)=(!b) ∧ run x 13 j=b := by
  have word : Has x (j-96) 106 (active b) :=
    data.append (by rw [show j-96+↑(96:Nat)=j by omega];exact tag)
  let r := Trace.window x (j-96+↑(106:Nat)) 4
  have small : r<16 := by
    have eq : r=r%2^4 := Trace.crop (Trace.real _ _ _) (Nat.le_refl _)
    rw [eq]
    exact Nat.mod_lt _ (by decide)
  have old := data.after 1 (m:=86) (by decide)
  have moved := (word.append (Trace.real _ _ 4)).after 13 (m:=84) (by decide)
  rw [show j-10=j-96+↑(1:Nat)+↑(85:Nat) by omega,
    show j-1=j-96+↑(13:Nat)+↑(82:Nat) by omega,
    ←old 85 (by decide),←moved 82 (by decide)]
  constructor
  · cases b <;> decide +kernel
  have e := outputs b ⟨r,small⟩
  refine ⟨e.1,?_⟩
  have high := moved 83 (by decide)
  rw [show j-96+↑(13:Nat)+↑(83:Nat)=j by omega] at high
  exact high.symm.trans e.2

theorem quiet_read (data : Has x (j-96) 96 ((Tile.cell b).view 11))
    (g : Guard x j 11 13) :
    run x 13 (j-1)=true ∧ run x 13 j=false := by
  have bed : Bed x j 11 [.cell b] := by rw [Bed];exact ⟨data,trivial⟩
  have y := ((bed.after g).phase (q:=0) (by decide)).head
  rw [Tile.init_eq,show (↑(Tile.cell b).width:Int)=96 by rfl] at y
  have low := y 82 (by simp [Tile.width])
  have high := y 83 (by simp [Tile.width])
  rw [show j+↑(13:Nat)-96+↑(82:Nat)=j-1 by omega] at low
  rw [show j+↑(13:Nat)-96+↑(83:Nat)=j by omega] at high
  rw [←low,←high]
  cases b <;> decide +kernel

end Rule30.Quick.Seven.Library.Braid.Lookup
