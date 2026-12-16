import Rule30.PentaTollSwiftBootRun
import Rule30.PentaTollSwiftWatch

/-! Alarm times on an arbitrary mixture of prescribed and
physical pickups. Quiet addresses on odd turns prevent the
initialization from giving a spurious stop. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot
open Rule30.HiddenTile.Holly.Home (period)
set_option Elab.async false

def launch (x : Row) (p : Program) (s : Menu) (k : Nat) :=
  if k%2=0 then (p (k/2)).mode.second.addr (pair x p s (k/2))
  else dest p s (k/2) (pair x p s (k/2))

def mark (x : Row) (p : Program) (s : Menu) (j : Nat) := (p j).hit (pair x p s j)

variable {p : Program} {s : Menu} {x : Row}

theorem even (x : Row) (p : Program) (s : Menu) (j : Nat) :
    launch x p s (2*j)=(p j).mode.second.addr (pair x p s j) := by
  rw [launch,if_pos (by omega),show 2*j/2=j by omega]

theorem odd (x : Row) (p : Program) (s : Menu) (j : Nat) :
    launch x p s (2*j+1)=dest p s j (pair x p s j) := by
  rw [launch,if_neg (by omega),show (2*j+1)/2=j by omega]

theorem Fits.watch (h : Fits x p s) : Eye.Watch x (launch x p s) := by
  constructor
  intro k
  obtain ⟨j,rfl|rfl⟩ := halves k
  · rw [even,depart,show period*(2*j)=length*j by unfold period length;omega,run_add]
    exact ⟨_,(h.effect j).launch⟩
  rw [odd,depart,show period*(2*j+1)=length*j+period by unfold period length;omega,
    run_add,run_add]
  exact ⟨_,(h.effect j).landing⟩

theorem Fits.fires (h : Fits x p s) (t : Nat) :
    plate.fires (run x t) ↔ ∃j,t=length*j+11235 ∧ mark x p s j=true := by
  rw [h.watch.spatial]
  constructor
  · rintro ⟨k,rfl,a⟩
    obtain ⟨j,rfl|rfl⟩ := halves k
    · rw [even,Card.alarm] at a
      exact ⟨j,by unfold anchor period length;omega,a⟩
    rw [odd] at a
    exact False.elim (closed _ _ _ _ a)
  rintro ⟨j,rfl,a⟩
  exact ⟨2*j,by unfold anchor period length;omega,by rw [even,Card.alarm];exact a⟩

theorem Fits.every (h : Fits x p s) (t : Nat) :
    (sparse (run x) t ↔ plate.fires (run x t)) ∧
    (matchAt (run x) t ↔ plate.fires (run x t)) :=
  ⟨(h.watch.taps t).trans (h.watch.spatial t).symm,
    (h.watch.vertical t).trans (h.watch.spatial t).symm⟩

end Rule30.Penta.Toll.Swift.Hold.Boot
