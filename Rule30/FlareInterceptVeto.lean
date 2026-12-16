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

/-- Remove the live pin at any positive command through arrival.
The same veto applies to every initial row satisfying Station. -/
def interceptEdit (x : Row) (k j : Nat) :=
  Copy.flip (run x (tickAt j)) (point (k-j))

def interceptTest (x : Row) (k j : Nat) :=
  Mill.splice (trace x 2) (trace (interceptEdit x k j) 2) (tickAt j)

variable {k j : Nat}

theorem restore (s : Station x k) (u : 0<j) (l : j≤k) (t : Nat) {a : Int}
    (b : a≤delta (k-j)+2) :
    run (interceptEdit x k j) t a=bit (38+a+39*↑(tickAt j+t)) := by
  let d := delta (k-j)
  let y := incoming x k j
  have h : Cut.PulseAt y 9 true := inFlight s u l
  have m : slide (interceptEdit x k j) d=Cut.cut y true := by
    rw [Cut.cut,show Cut.lag true=4 by decide,show Cut.pin true=8 by decide]
    dsimp only [y]
    rw [shifted _ _ u]
    funext i
    change Copy.flip _ _ (i+d) = _
    simp only [interceptEdit,Copy.flip,slide,d,tickAt,show i+delta (k-j)=point (k-j)
      ↔ i=8 by unfold delta point base;omega]
  have z := held h t (a:=a-d) (by unfold d;omega)
  rw [←m,slideRun,slide,show a-d+d=a by omega] at z
  rw [z]
  exact same (by unfold tickAt d delta Cut.lag;simp;omega)

theorem suppress (s : Station x k) (u : 0<j) (l : j≤k) (t : Nat) :
    ¬double (interceptTest x k j) t := by
  by_cases e : t<tickAt j
  · have q := s.pair.2 t (by unfold tickAt at e;unfold event;omega)
    simpa only [interceptTest,Mill.splice,double,if_pos e,
      if_pos (show t-1<tickAt j by omega)] using q
  have g (r : Nat) (a : tickAt j≤r) : interceptTest x k j r=Mill.Socket.clock r := by
    rw [interceptTest,Mill.splice,if_neg (by omega),trace,
      restore s u l _ (by unfold delta;omega),Nat.add_sub_of_le a]
    rfl
  by_cases f : t=tickAt j
  · rw [f]
    have a : tickAt j-1<tickAt j := by unfold tickAt;omega
    intro z
    apply s.pair.2 _ (by unfold event tickAt;omega : tickAt j<event k)
    obtain ⟨q,w,y⟩ := z
    rw [interceptTest,Mill.splice,if_pos a] at w
    rw [interceptTest,Mill.splice,if_neg (by omega),Nat.sub_self,trace,run,
      interceptEdit,Copy.flip,if_neg (by unfold point base;omega)] at y
    exact ⟨q,w,y⟩
  intro z
  have r := Mill.Socket.untouched z.1
  rcases r with a|a
  · exact Bool.noConfusion (z.2.1.symm.trans ((g _ (by omega)).trans a))
  exact Bool.noConfusion (z.2.2.symm.trans ((g _ (by omega)).trans a))

def remove (n : Nat) :=
  Copy.flip (run (seed n true) (meet n)) (point (slot n-turn n))

theorem only (n : Nat) (i : Int) :
    remove n i≠run (seed n true) (meet n) i ↔ i=point (slot n-turn n) := by
  rw [remove,Copy.flip];split <;> simp_all

theorem post (n t : Nat) :
    run (remove n) t 2=Mill.Socket.clock (meet n+t) := by
  exact restore (armed (slot n)) (j:=turn n) (by unfold turn;omega)
    (by unfold slot turn;omega) t (a:=2) (by unfold delta;omega)

def test (n : Nat) := Mill.splice (trace (seed n true) 2) (trace (remove n) 2) (meet n)

theorem veto (n t : Nat) : ¬double (test n) t :=
  suppress (armed (slot n)) (j:=turn n) (by unfold turn;omega) (by unfold slot turn;omega) t

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Intercept
