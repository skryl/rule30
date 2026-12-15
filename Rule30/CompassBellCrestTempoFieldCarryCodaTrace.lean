import Rule30.CompassBellCrestTempoFieldCarryCodaDecision

/-! An intervention remains confined to its two specified times. All later
pairs up to and including the final one still occur on the edited run. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Coda
open Pulse (Word)
open Recur
open Choral
open Lilt (pulse)
open Rule30.HiddenTile
open Routing.Op (LeftEq Pins)


open Fir (view)

variable {m : Menu} {k i n j t : Nat} {e f : Bool}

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

theorem traceEnd (m : Menu) (e f : Bool) (l : k<n) (t : Nat) :
    Ping.atSite (Tap.trace (start m n) k e f) (Recur.anchor n+t)=
      Oak.wave (Recur.flip (emits m false n) e f) t := by
  obtain ⟨a,b⟩ := restored m e f l (Nat.le_refl n)
  rw [Nat.sub_self,build] at a
  have g := Choral.emitted a
  rw [b,flipResult] at g
  have p := Oak.Last.wave g t
  rw [Recur.out,Fir.view_run,view,←run_add,←Tap.same _ _ _ _ (by unfold period;omega),
    ←Nat.add_assoc] at p
  exact p

theorem edits (m : Menu) (e f : Bool) (l : k<n) :
    Tracks (Tap.trace (start m n) k e f) (Tap.trace (Choral.initial m false) k e f) n :=
  ⟨fun _ q => traced m e f (by omega) q,fun _ q => off (traceEnd m e f l) q⟩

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
  exact ((ready m n).trace k _ _ _ (by unfold span period;omega) _ (by unfold span period;omega)).trans f

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Coda
