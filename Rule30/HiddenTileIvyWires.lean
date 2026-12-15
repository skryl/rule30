import Rule30.HiddenTileIvyPins

/-! All packets, raw apertures and detector traces are unchanged.
Only the input packet uses the two adjacent sites. -/
namespace Rule30.HiddenTile.Ivy.Literal
open Willow (Slot older newer)
open Twig (Feed Strike state)
open Fifo (packet)

def slots (r : Nat → Row) (k : Nat) : Slot :=
  if k=0 then Willow.pair (r 0 16856) (r 0 16857) else packet r k

variable {x y : Row} {i : Slot} {f : Feed} {d j k : Nat} {r s : Nat → Row}

theorem Mounted.packet (g : Mounted x f i) (k : Nat) :
    slots (run x) k=state f 0 i k := by
  by_cases z : k=0
  · rw [slots,if_pos z,z,state]
    change Willow.pair (x 16856) (x 16857)=i
    rw [g.pins.1,g.pins.2,Twig.pair.restore]
  have e := (Starts.after g (k:=k) (by omega)).stored 0
  rw [orbit,machine,Fir.view_run] at e
  change run x (period*k) 16860=older (state f 0 i k) ∧
    run x (period*k) 16863=newer (state f 0 i k) at e
  rw [slots,if_neg z,Fifo.packet,e.1,e.2,Twig.pair.restore]

theorem Mounted.editedPacket (g : Mounted x f i) (a : occupied x k)
    (v : Strike d j) (u : Nat) :
    slots (veto x k d j) (k+1+u)=updated f 0 i k (k+1+u) := by
  have e := (Starts.restart g (k:=k) a v).stored u
  have z : machine (veto x k d j (period*(k+1+u)))=
      run (restart (machine x) k d j) (194945*u) := by
    rw [←show edit (machine x) k d j (period*(k+1+u))=
      machine (veto x k d j (period*(k+1+u))) by
        rw [machine,veto,machine,Willow.view_change,
          show (943:Int)+↑j-16856= -15913+↑j by omega];rfl,
      Nat.mul_add,edit.after _ _ _ _ _ v]
    rfl
  rw [←z,machine,Fir.view,Fir.view] at e
  rw [slots,if_neg (by omega),Fifo.packet,
    show veto x k d j (period*(k+1+u)) 16860=_ from e.1,
    show veto x k d j (period*(k+1+u)) 16863=_ from e.2,Twig.pair.restore,
    updated.after,Nat.zero_add]

theorem Mounted.window (g : Mounted x f i) (h : Ready y f i) (k u : Nat) (l : u<232) :
    aperture x k u=aperture y k u := by
  have e := ((g.raw k).1 u l).trans ((h.raw k).1 u l).symm
  simpa only [Int.zero_add] using e

theorem Mounted.equivalent (g : Mounted x f i) (h : Ready y f i) :
    (∀t,run x t 0=run y t 0) ∧
    (∀k,slots (run x) k=Fifo.packet (run y) k) ∧
    (∀k u : Nat,u<232 → aperture x k u=aperture y k u) ∧
    ∀k,occupied x k → ∀d j,Strike d j →
      (∀t,veto x k d j t 0=veto y k d j t 0) ∧
      ∀u,slots (veto x k d j) (k+1+u)=Fifo.packet (veto y k d j) (k+1+u) := by
  refine ⟨g.same h,fun k => (g.packet k).trans (Fifo.actual h k).symm,g.window h,?_⟩
  intro k a d j v
  have b := (h.read k).mpr ((g.read k).mp a)
  exact ⟨g.changed h a v,fun u => (g.editedPacket a v u).trans (h.changedPacket b v u).symm⟩

end Rule30.HiddenTile.Ivy.Literal
