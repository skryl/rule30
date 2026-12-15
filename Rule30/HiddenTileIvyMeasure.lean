import Rule30.HiddenTileIvyCounter

/-! Full runs keep their reserve bit. The oscillator is
periodic for the entire run, with one traversal as period. -/
namespace Rule30.HiddenTile.Ivy
open Willow (Slot)
open Twig (Strike state Feed)

variable {x : Row} {i : Slot} {f : Feed} {k d j : Nat}

theorem Ready.changedPacket (g : Ready x f i) (a : occupied x k)
    (v : Strike d j) (u : Nat) :
    Fifo.packet (veto x k d j) (k+1+u)=updated f 0 i k (k+1+u) := by
  have e := (Aligned.restart g (k:=k) a v).stored u
  have z : machine (veto x k d j (period*(k+1+u)))=
      run (restart (machine x) k d j) (194945*u) := by
    rw [←show edit (machine x) k d j (period*(k+1+u))=
      machine (veto x k d j (period*(k+1+u))) by
        rw [machine,veto,machine,Willow.view_change,
          show (943:Int)+↑j-16856= -15913+↑j by omega];rfl,
      Nat.mul_add,edit.after _ _ _ _ _ v]
    rfl
  rw [←z,machine,Fir.view,Fir.view] at e
  rw [Fifo.packet,show veto x k d j (period*(k+1+u)) 16860=_ from e.1,
    show veto x k d j (period*(k+1+u)) 16863=_ from e.2,Twig.pair.restore,updated.after]

namespace Count
open CTS (Program)

variable {p : Program}

theorem constantFull (p : Program) (n k : Nat) : state (maps p) n 3 k=3 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [state,ih];rfl

theorem Loaded.active (g : Loaded x p 3) (k : Nat) : occupied x k := by
  rw [Ready.read g,constantFull]
  rfl

theorem Loaded.renew (g : Loaded x p 3) :
    Cyclic (run x) 0 (period*p.size) ∧ ∀t,¬emptyAt (run x) 0 t := by
  constructor
  · intro t _
    have e := Ready.compareClock g (repeats p) (t/period) (t%period) (Nat.mod_lt _ (by decide))
    rw [Nat.div_add_mod,constantFull,constantFull] at e
    exact Decidable.byContradiction (fun u => (by simp [differs] : ¬differs 3 3 (t%period)) (e.mp u))
  intro t
  rw [Ready.empty g]
  rintro ⟨k,_,u⟩
  rw [constantFull] at u
  exact (by decide : (3:Slot)≠0) u

theorem Loaded.reference (g : Loaded x p 3) (k : Nat) :
    run x (194945*k) 16863=true ∧ run x (194945*k+16075) 1733=true := by
  have b := (Aligned.stored g k).2
  rw [machine,Fir.view_run,Fir.view,constantFull] at b
  refine ⟨b,?_⟩
  rw [←(position x k).2,sampleAt,(Ready.raw g k).2.2.2.1,constantFull]
  rfl

end Count
end Rule30.HiddenTile.Ivy
