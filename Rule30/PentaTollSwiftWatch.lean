import Rule30.PentaTollSwiftRun

/-! Continuous Toll detectors on the unbounded two-turn
schedule. Odd turns are always silent. -/
namespace Rule30.Penta.Toll.Swift
open Rule30.HiddenTile.Holly.Home (period)
set_option Elab.async false

def launch (x : Row) (p : Program) (k : Nat) :=
  if k%2=0 then (p (k/2)).act.second.addr (pair x p (k/2))
  else (p (k/2)).dest (pair x p (k/2))

def mark (x : Row) (p : Program) (j : Nat) :=
  (p j).act==.stop && receive p x j && !carry p (receive p x) j

variable {p : Program} {x : Row}

theorem even (x : Row) (p : Program) (j : Nat) :
    launch x p (2*j)=(p j).act.second.addr (pair x p j) := by
  rw [launch,if_pos (by omega),show 2*j/2=j by omega]

theorem odd (x : Row) (p : Program) (j : Nat) :
    launch x p (2*j+1)=(p j).dest (pair x p j) := by
  rw [launch,if_neg (by omega),show (2*j+1)/2=j by omega]

theorem halves (k : Nat) : ∃j,k=2*j ∨ k=2*j+1 := ⟨k/2,by omega⟩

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
    · rw [even,Kind.mark] at a
      exact ⟨j,by unfold anchor period length;omega,a⟩
    rw [odd,Rule.dest] at a
    split at a
    · exact False.elim ((show ∀q,Eye.launchState q≠2 by decide) _ a)
    exact False.elim ((show ∀q,Eye.state q false≠2 by decide) _ a)
  rintro ⟨j,rfl,a⟩
  exact ⟨2*j,by unfold anchor period length;omega,by rw [even,Kind.mark];exact a⟩

theorem Fits.every (h : Fits x p) (t : Nat) :
    (sparse (run x) t ↔ plate.fires (run x t)) ∧
    (matchAt (run x) t ↔ plate.fires (run x t)) :=
  ⟨(h.watch.taps t).trans (h.watch.spatial t).symm,
    (h.watch.vertical t).trans (h.watch.spatial t).symm⟩

end Rule30.Penta.Toll.Swift
