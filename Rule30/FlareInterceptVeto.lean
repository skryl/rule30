import Rule30.FlareInterceptMeet

/-! Killing the one arriving cell on a separate copy keeps site
two on the unbroken clock for the rest of time. -/

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Intercept
open Mill (base point Station Arrival First trace double event slide delta incoming)
open Mill.Socket (bare Quiet)
set_option Elab.async false

variable {x : Row} {b : Bool}
open Mill (slideRun shifted)
private theorem held (s : Cut.PulseAt x 9 b) (t : Nat) {a : Int} (u : a≤2) :
    run (Cut.cut x b) t a=bit (38+a+39*(↑(Cut.lag b)+↑t)) := by
  have g := Cut.sizes b
  by_cases l : t<Cut.delay b
  · rw [Cut.baseRun (Cut.west (Cut.contact s) b) t _ (by
      unfold Cut.total at g;unfold Cut.pin;omega)]
    exact same (by unfold Cut.pin;omega)
  have v := (Cut.lock s).keep (by unfold Cut.phaseAt;omega) (t-Cut.delay b)
  rw [←run_add,Nat.add_sub_of_le (by omega)] at v
  rw [v.1 _ (by omega)]
  unfold Cut.total at g
  exact same (by unfold Cut.phaseAt Cut.total;omega)

def remove (n : Nat) :=
  Copy.flip (run (seed n true) (meet n)) (point (slot n-turn n))

theorem only (n : Nat) (i : Int) :
    remove n i≠run (seed n true) (meet n) i ↔ i=point (slot n-turn n) := by
  rw [remove,Copy.flip];split <;> simp_all

theorem post (n t : Nat) :
    run (remove n) t 2=Mill.Socket.clock (meet n+t) := by
  let d := delta (slot n-(turn n))
  let y := incoming (seed n true) (slot n) (turn n)
  have h : Cut.PulseAt y 9 true :=
    inFlight (armed (slot n)) (by unfold turn;omega) (by unfold slot turn;omega)
  have m : slide (remove n) d=Cut.cut y true := by
    rw [Cut.cut,show Cut.lag true=4 by decide,show Cut.pin true=8 by decide]
    dsimp only [y]
    rw [shifted _ _ (by unfold turn;omega)]
    funext i
    change Copy.flip _ _ (i+d) = _
    simp only [remove,Copy.flip,slide,d,meet,tickAt,show i+delta (slot n-(turn n))=point (slot n-turn n)
      ↔ i=8 by unfold delta point base;omega]
  have z := held h t (a:=2-d) (by unfold d delta;omega)
  rw [←m,slideRun,slide,show 2-d+d=2 by omega] at z
  rw [z,Mill.Socket.clock]
  exact same (by unfold meet tickAt d delta slot Cut.lag;simp;omega)

def test (n : Nat) := Mill.splice (trace (seed n true) 2) (trace (remove n) 2) (meet n)

theorem veto (n t : Nat) : ¬double (test n) t := by
  by_cases l : t<meet n
  · have v := (first (slot n)).2 t (by unfold meet tickAt turn at l;unfold event slot;omega)
    simpa only [test,Mill.splice,double,if_pos l,if_pos (show t-1<meet n by omega),seed] using v
  have g (u : Nat) (a : meet n≤u) : test n u=Mill.Socket.clock u := by
    rw [test,Mill.splice,if_neg (by omega),trace,post,Nat.add_sub_of_le a]
  by_cases f : t=meet n
  · rw [f]
    have a : meet n-1<meet n := by unfold meet tickAt turn;omega
    intro z
    apply (first (slot n)).2 _ (by unfold event slot meet tickAt turn;omega : meet n<event (slot n))
    obtain ⟨q,w,u⟩ := z
    rw [test,Mill.splice,if_pos a] at w
    rw [test,Mill.splice,if_neg (by omega),Nat.sub_self,trace,run,remove,Copy.flip,
      if_neg (by unfold point base;omega)] at u
    exact ⟨q,w,u⟩
  intro z
  have r := Mill.Socket.untouched z.1
  rcases r with a|a
  · exact Bool.noConfusion (z.2.1.symm.trans ((g _ (by omega)).trans a))
  exact Bool.noConfusion (z.2.2.symm.trans ((g _ (by omega)).trans a))

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Intercept
