import Rule30.PentaTollSwiftHoldRun
import Rule30.PentaTollSwiftWatch

/-! The ordinary alarm at every tick, including the two slots
where the bit is held inside the packet. -/
namespace Rule30.Penta.Toll.Swift.Hold
open Rule30.HiddenTile.Holly.Home (period)
set_option Elab.async false

def launch (x : Row) (p : Program) (k : Nat) :=
  if k%2=0 then (p (k/2)).mode.second.addr (pair x p (k/2))
  else dest p (k/2) (pair x p (k/2))

def mark (x : Row) (p : Program) (j : Nat) := (p j).hit (pair x p j)

variable {p : Program} {x : Row}

theorem even (x : Row) (p : Program) (j : Nat) :
    launch x p (2*j)=(p j).mode.second.addr (pair x p j) := by
  rw [launch,if_pos (by omega),show 2*j/2=j by omega]

theorem odd (x : Row) (p : Program) (j : Nat) :
    launch x p (2*j+1)=dest p j (pair x p j) := by
  rw [launch,if_neg (by omega),show (2*j+1)/2=j by omega]

theorem Fits.watch (h : Fits x p) : Eye.Watch x (launch x p) := by
  constructor
  intro k
  obtain ⟨j,rfl|rfl⟩ := halves k
  · rw [even,depart,show period*(2*j)=length*j by unfold period length;omega,run_add]
    exact ⟨_,(h.effect j).launch⟩
  rw [odd,depart,show period*(2*j+1)=length*j+period by unfold period length;omega,
    run_add,run_add]
  exact ⟨_,(h.effect j).landing⟩

theorem Fits.fires (h : Fits x p) (t : Nat) :
    plate.fires (run x t) ↔ ∃j,t=length*j+11235 ∧ mark x p j=true := by
  rw [h.watch.spatial]
  constructor
  · rintro ⟨k,rfl,a⟩
    obtain ⟨j,rfl|rfl⟩ := halves k
    · rw [even,Card.alarm] at a
      exact ⟨j,by unfold anchor period length;omega,a⟩
    rw [odd] at a
    exact False.elim (closed _ _ _ a)
  rintro ⟨j,rfl,a⟩
  exact ⟨2*j,by unfold anchor period length;omega,by rw [even,Card.alarm];exact a⟩

theorem Fits.every (h : Fits x p) (t : Nat) :
    (sparse (run x) t ↔ plate.fires (run x t)) ∧
    (matchAt (run x) t ↔ plate.fires (run x t)) :=
  ⟨(h.watch.taps t).trans (h.watch.spatial t).symm,
    (h.watch.vertical t).trans (h.watch.spatial t).symm⟩

end Rule30.Penta.Toll.Swift.Hold
