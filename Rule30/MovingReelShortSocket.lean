import Rule30.MovingReelShortCheck

/-! The middle port uses a proved pair for the live packet. -/
namespace Rule30.MovingReel
namespace Retry
namespace Short
open ForwardLoom.Braid.Bell110Dock.Cert
open ForwardLoom.Braid.Bell110Dock.Cert renaming control → programRow
open Routing (Op)
open Routing.Op (LeftEq readied)
open Packet (Has agree evolve)
open CyclicScan HiddenTile HiddenTile.Holly.Home
open Two.Feedback.Control

open Two.Feedback
open Plan.Packed (pack pack_bit pack_lt)
open ForwardLoom.Braid (view)

variable {x y : Row} {p : Five.State} {i : Retry}

theorem edges (h : Five.Held x (Shuttle.socket y) p) (r : Nat) (g : r<16) :
    Strip (Ruler.frame x r) (-22) 2 (CyclicScan.Trip.drive (0+r)) := by
  let j : Fin 4 := ⟨pack (fun i => x (-22+↑(30:Nat)+↑i)) 2,pack_lt _ _⟩
  have b : Has x (-22+↑(30:Nat)) 2 j.val := by
    intro i hi
    simp [j,pack_bit,hi]
  have a := (((Shuttle.front h).append b).after (m:=2) r (by omega)).replace
    (Nat.le_refl _) (Shuttle.pairs p j ⟨r,g⟩)
  intro i l
  rw [Ruler.frame,show -22+↑i+↑r= -22+↑r+↑i by omega,Nat.zero_add]
  exact (a _ l).symm

theorem outlet (h : Five.Held x (Shuttle.socket (go y)) p) :
    Has x (-1816) 1816 socket ∧
    ∀r : Nat,r<947 → (seam>>>1831).testBit r=run x r (-869) := by
  have a := readback releaseSafe launchOK
    ((Shuttle.western h).trans (releasePlan y)) (last y)
  have f : Has (Ruler.frame x 16) (-1816) 1794 rise := by
    intro j l
    have z := a.1 j l
    rw [Twin.after,view] at z
    rw [Ruler.frame,show -1816+↑j+↑(16:Nat)= -6+(-↑(1794:Nat)+↑j) by omega]
    exact z
  have z := fenced (x:=x) (j:= -1816) slotOK (by decide) (by decide)
    (fun r g => by rw [show (-1816:Int)+↑(1794:Nat)= -22 by decide];exact edges h r g) f
  refine ⟨?_,?_⟩
  · have t : Has x (-1816+↑(1794:Nat)) 22 3645530 := by
      intro i l;rw [show (-1816:Int)+↑(1794:Nat)= -22 by decide]
      rw [h.base _ (by omega),Shuttle.socket,if_neg (by omega),
        show (-22+↑i+22:Int).toNat=i by omega]
    exact (z.1.append t).replace (by decide) (by decide +kernel)
  intro r l
  by_cases g : r<16
  · exact z.2 r g
  have q := a.2 (r-16) (by omega)
  rw [Nat.testBit_shiftRight,Twin.after,ForwardLoom.Braid.view_run,view,←run_add,
    show 16+(r-16)=r by omega] at q
  rw [Nat.testBit_shiftRight,show 1831+r=1847+(r-16) by omega];exact q

theorem occupied (h : Retry.Trip x y i) :
    Five.Held (Twin.after x 156 (-79)) (Shuttle.socket (go y))
      (Shuttle.Dual.tag (MovingReel.table Retry.table i.readout.tally)) := by
  have a := (Register.collect (y:=pipeline y) h.data h.base).2
  have b := Shuttle.Dual.finish (f:=MovingReel.table Retry.table) (z:=i.readout.tally)
    (y:=Shuttle.socket (go y)) a
  rw [Twin.combine] at b;exact b

theorem recorded (h : Retry.Trip x y i) :
    Has x (-2051) 2051 origin ∧
    ∀r : Nat,r<1103 → (seam>>>1675).testBit r=run x r (-948) := by
  have q := outlet (occupied h)
  have z : Has (Shuttle.socket (go y)) (-1816) 1816 socket :=
    fun j l => (q.1 j l).trans ((occupied h).base _ (by omega))
  have u := readback (x:=x) collectSafe gatherOK (by rw [collectPlan];exact h.base) z
  refine ⟨u.1,?_⟩
  intro r l
  by_cases e : r<156
  · exact u.2 r (by omega)
  have a := q.2 (r-156) (by omega)
  rw [Nat.testBit_shiftRight,Twin.after,ForwardLoom.Braid.view_run,view,←run_add,
    show 156+(r-156)=r by omega] at a
  rw [Nat.testBit_shiftRight,show 1675+r=1831+(r-156) by omega];exact a

end Short
end Retry
end Rule30.MovingReel
