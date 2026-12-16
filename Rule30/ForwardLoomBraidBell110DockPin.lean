import Rule30.ForwardLoomBraidBell110DockLatch

namespace Rule30.ForwardLoom.Braid.Bell110Dock
open Pulse110 (Phase Holds stored)
open Bell110 (Ready lap)
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly (Value entry data width)
open Routing.Op (LeftEq readied)

/-- A vertical six-tick sample on the same two sites each lap. -/
def Read (x : Row) (d : Bool) :=
  x (-1)=d ∧ ∀i : Fin 6,run x i.val (-6)=((!d) && decide (i.val=5))

variable {x : Row} {d : Bool}

theorem Raw.read (h : Raw x d) : Read x d := by
  refine ⟨h.2,?_⟩
  intro i
  let z := view x (-9)
  have b : z 8=d := h.2
  have cmd : Packet.Has z (-31) 31 Bell110.receive.bits :=
    (readied Bell110.safeReceive h.1.1).1
  have g := Bell110.ninth h.1.2
  rw [show view x (-9) 8=d from b] at g
  have u := (cmd.append g).after i.val (m:=40-2*i.val) (by omega)
  have r := u (34-i.val) (by omega)
  rw [show (-31:Int)+↑i.val+↑(34-i.val)=3 by omega] at r
  have e : run z i.val 3=run x i.val (-6) := by
    rw [show z=view x (-9) from rfl,view_run]
    rfl
  exact e.symm.trans (r.symm.trans (Bell110.pattern d i))

theorem trace (d : Bool) (east : Row) (k : Nat) :
    Read (run (seed latch (pick d) east) (period*k+17)) d := by
  have a := ((arrive (initial latch (pick d) east)).forever k).read
  rwa [←run_add,Nat.add_comm] at a

theorem overwrite (d : Bool) (east : Row) (n : Nat) (v : Bool) (k : Nat) :
    let x := run (seed latch (pick d) east) (period*n+17)
    Read x d ∧ Read (run (edit x (-1) v) (period*k)) v := by
  have a := (arrive (initial latch (pick d) east)).forever n
  rw [←run_add,Nat.add_comm] at a
  exact ⟨a.read,((a.1.set v).forever k).read⟩

theorem onlyOne (x : Row) (d : Bool) (j : Int) (g : j≠ -1) :
    edit x (-1) d j=x j := by simp [edit,Ne.symm g]

theorem rawStart (d : Bool) (east : Row) :
    let x := run (seed latch (pick d) east) 17
    Raw x d ∧ ∀j : Nat,j<8 → x (-9+↑j)=false := by
  have h := arrive (initial latch (pick d) east)
  refine ⟨h,?_⟩
  intro j u
  have q := h.1.2 j u
  change (0:Nat).testBit j=view (run (seed latch (pick d) east) 17) (-9) (0+↑j) at q
  simpa [view] using q.symm

end Rule30.ForwardLoom.Braid.Bell110Dock
