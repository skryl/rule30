import Rule30.CompassBellCrestTempoFieldCarryAltoSource

/-! Earlier two-contact interventions change the stationary receiver without changing its launch times. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Alto
open Pulse (Word)
open Recur
open Rule30.HiddenTile
open Routing.Op (LeftEq Pins)
open Fir (view)
open Lilt (pulse)


open Choral
variable {m : Menu} {k i n j t : Nat} {e f : Bool} {w : Word}

theorem restored (m : Menu) (e f : Bool) (l : k<i) (a : i≤n) :
    let x := Tap.trace (start m n) k e f (period*i)
    LeftEq x (build m i (n-i)) ∧ x 0=Recur.flip (Recur.state m false i) e f := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases q : i=k
    · subst i
      obtain ⟨h,b⟩ := loaded (m:=m) (show k≤n by omega)
      rw [show n-k=n-(k+1)+1 by omega,build,Choral.turnMake] at h
      have c := (Tap.control h e f).returned
      rw [Tap.restored,b] at c
      dsimp only
      rw [show period*(k+1)=period*k+9182+(period-9182) by unfold period;omega,Tap.past]
      exact c
    obtain ⟨b,c⟩ := ih (by omega) (by omega)
    rw [show n-i=n-(i+1)+1 by omega] at b
    dsimp only
    rw [Nat.mul_succ,Tap.same _ _ _ _ (by unfold period;omega)]
    exact ⟨(pass b).1,by rw [(pass b).2,c,flipResult,Recur.state]⟩

theorem renewed (m : Menu) (e f : Bool) (l : k<i) (a : i≤n) :
    Contacts (Tap.trace (start m n) k e f (period*i+8614)) (-8614)
      (Recur.flip (Recur.state m false i) e f) (m i) := by
  obtain ⟨p,b⟩ := Choral.activated m false
  obtain ⟨g,q⟩ := Tap.later p e f l
  rw [b] at q
  have u := Choral.primed g.covered
  have v := (Recur.start u.1).arrive.2
  rw [u.2.1,q,Choral.depart,Fir.view_run,←run_add,←Tap.same _ _ _ _ (by unfold period;omega)] at v
  apply Carry.contacts
  intro j hj
  have f := v j hj
  rw [view,show (-7514:Int)+(0-1100+↑j)= -8614+↑j by omega] at f
  exact ((agrees m n).trace k _ _ _ (by unfold span period;omega) _ (by unfold span period;omega)).trans f


def edited (w : Word) (k : Nat) (e f : Bool) := Tap.trace (code.row w) k e f

theorem endEdit (l : k<Coda.last w 1) (e f : Bool) :
    End (edited w k e f) (Coda.last w 1) (Recur.flip (Chime.root (Trill.seq w)) e f) := by
  obtain ⟨a,b⟩ := restored (Coda.controls w) e f l (Nat.le_refl _)
  rw [Nat.sub_self,build,(root w).2] at a
  have p := entrance a
  rw [b,(root w).1,Recur.out,join,←Tap.same _ _ _ _ (by unfold period;omega)] at p
  rw [edited,launch,row]
  exact ⟨p,Tap.same _ _ _ _ (by unfold Recur.anchor period;omega)⟩

theorem pressure (m : Menu) (k i : Nat) (e f : Bool) :
    diff (Tap.trace (Choral.initial m false) k e f) (Recur.anchor i+54) := by
  by_cases l : i<k
  · have h := (Choral.activated m false).1
    rw [diff,Ping.atSite,Ping.atSite,
      Echo.unchanged h k e f (by unfold Recur.anchor period;omega),
      Echo.unchanged h k e f (by unfold Recur.anchor period;omega)]
    exact normal _ _
  have h := Echo.changes m k e f
  rw [diff,Ping.atSite,Ping.atSite,
    Lilt.future h (by unfold Recur.anchor period;omega),
    Lilt.future h (by unfold Recur.anchor period;omega)]
  exact normal _ _

theorem modified (l : k<Coda.last w 1) (e f : Bool) :
    Covered (edited w k e f) (Coda.last w 1) (Recur.flip (Chime.root (Trill.seq w)) e f) := by
  refine ⟨?_,endEdit l e f⟩
  intro i p
  rw [edited,launch,row,diff,
    traced _ _ _ (by omega) (by unfold Recur.anchor period;omega),
    traced _ _ _ (by omega) (by unfold Recur.anchor period;omega)]
  exact pressure _ _ _ _ _

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Alto
